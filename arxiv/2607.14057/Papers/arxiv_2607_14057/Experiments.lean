module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, Anders R. Johnson, Shelby
   W. Woodrum, "Adaptivity in Local Kernel Based Methods for Approximating Solutions to the
   Poisson Equation", arXiv:2607.14057, https://arxiv.org/abs/2607.14057v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14057.Estimator
public import Papers.arxiv_2607_14057.Adaptive
public import PaperLib.NumericalAnalysis.ScatteredData.LocalReproduction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Computational Experiments, Test Domains, and 2D Collocation Witness (`arXiv:2607.14057`, Sec. 8)

This module formalizes the experimental domains $\Omega_1$ and $\Omega_2$, test functions
$u_1, u_2, u_3, u_4$, rotation matrix $R$, adaptive parameter selections, normalized matrix-inverse
decay averages, and a concrete 2D six-node collocation invertibility witness from Section 8 of
*"Adaptivity in Local Kernel Based Methods for Approximating Solutions to the Poisson Equation"*
(`arXiv:2607.14057`).

## Main declarations

* `Papers.arxiv_2607_14057.omega1`, `mem_omega1_iff`, `isCompact_omega1`, `convex_omega1`,
  `nonempty_interior_omega1`, `volume_omega1_eq_one`: the unit square domain $\Omega_1 = [0,1]^2$
  and its area (`main.tex:677`).
* `Papers.arxiv_2607_14057.omega2Radius`, `omega2`, `mem_omega2_iff_disk_diff_quad4`,
  `isCompact_omega2`, `omega2_boundary_disjoint_open_quad4`, `volume_omega2_eq_one`: the slotted
  disk domain $\Omega_2$ of radius $\sqrt{4/(3\pi)}$ and area $1$ (`main.tex:706–712`).
* `Papers.arxiv_2607_14057.testNodesY`, `testParamA`, `testU1`, `testU2`, `testU3`, `rotMatR`,
  `testTheta`, `testU4`, `contDiff_testU1`, `contDiff_testU2`, `contDiffOn_testU3_omega1`,
  `continuousAt_testU4_one_zero`, `not_differentiableAt_testU4_one_zero`: test functions and
  regularity properties (`main.tex:678–704, 798`).
* `Papers.arxiv_2607_14057.expRho`, `expStencilSize`, `expPerturb`, `expZeta`, `expMaxLevels`,
  `expTol`, `expTol_strictMono`, `log10_expTol`, `isCondition1_expParams`,
  `normalizedInvEntry`, `weightedDecayAverage`, `apply_le_errorRatio`: experimental parameters,
  decay normalization, and error ratio (`main.tex:715, 728–733, 753, 766, 788`).
* `Papers.arxiv_2607_14057.isUnit_shiftedSaddleMatrix_sixPoint`, `sixPointInOmega1`,
  `sixPointInOmega1_mem_omega1`, `sixPointInOmega1_zero_mem_interior_omega1`,
  `sixPointInOmega1_mem_frontier_omega1`, `isUnit_shiftedSaddleMatrix_sixPointInOmega1`,
  `sixPointCollocMatrix`, `isUnit_sixPointCollocMatrix`: 2D non-vacuity and global collocation
  invertibility witnesses.

## Source correspondence

* `main.tex` (`\label{sec:Experiments}`, L671–819).
-/

public section

namespace Papers.arxiv_2607_14057

open Set Function Filter Metric MeasureTheory
open scoped Matrix RealInnerProductSpace Topology ContDiff ENNReal

/-! ### 1. Experimental Domains $\Omega_1$ and $\Omega_2$ -/

section Domains

/-- First experimental domain $\Omega_1 = \{\mathbf{x} \in \mathbb{R}^2 :
\|\mathbf{x} - 0.5 \cdot \mathbf{1}\|_\infty \le 0.5\}$ (`main.tex:677`). -/
noncomputable def omega1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖WithLp.toLp ⊤ (fun i : Fin 2 ↦ x i - 1 / 2)‖ ≤ 1 / 2}

/-- Definitional characterization of `omega1`. -/
theorem omega1_def :
    omega1 = {x : EuclideanSpace ℝ (Fin 2) |
      ‖WithLp.toLp ⊤ (fun i : Fin 2 ↦ x i - 1 / 2)‖ ≤ 1 / 2} := by
  rfl

private lemma norm_toLp_top_finTwo_le_iff (v : Fin 2 → ℝ) {r : ℝ} :
    ‖WithLp.toLp ⊤ v‖ ≤ r ↔ |v 0| ≤ r ∧ |v 1| ≤ r := by
  rw [PiLp.norm_eq_ciSup]
  constructor
  · intro h
    have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ v) i‖) :=
      (Set.finite_range _).bddAbove
    have h0 : ‖(WithLp.toLp ⊤ v) 0‖ ≤ r :=
      (le_ciSup hbdd (0 : Fin 2)).trans h
    have h1 : ‖(WithLp.toLp ⊤ v) 1‖ ≤ r :=
      (le_ciSup hbdd (1 : Fin 2)).trans h
    simpa [Real.norm_eq_abs] using And.intro h0 h1
  · rintro ⟨h0, h1⟩
    refine ciSup_le fun i ↦ ?_
    fin_cases i
    · simpa [Real.norm_eq_abs] using h0
    · simpa [Real.norm_eq_abs] using h1

private lemma norm_toLp_top_finTwo_eq_max (v : Fin 2 → ℝ) :
    ‖WithLp.toLp ⊤ v‖ = max |v 0| |v 1| := by
  refine le_antisymm ?_ ?_
  · rw [norm_toLp_top_finTwo_le_iff v]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  · refine max_le ?_ ?_
    · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ v) 0
    · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ v) 1

/-- Coordinate characterization $\mathbf{x} \in \Omega_1 \iff x_0 \in [0, 1] \land x_1 \in [0, 1]$
(`main.tex:677`). -/
@[simp, grind =]
theorem mem_omega1_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ omega1 ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [omega1_def, Set.mem_ofPred_eq,
    norm_toLp_top_finTwo_le_iff (fun i : Fin 2 ↦ x i - 1 / 2)]
  simp only [Set.mem_Icc, abs_sub_le_iff]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> constructor <;> linarith

/-- Identification of `omega1` with the canonical 2D hypercube `[0, 1]^2`. -/
theorem omega1_eq_Icc_pi :
    omega1 = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1} := by
  ext x
  simp only [mem_omega1_iff, Set.mem_ofPred_eq, Fin.forall_fin_two]

/-- Compactness of $\Omega_1$. -/
theorem isCompact_omega1 : IsCompact omega1 := by
  rw [omega1_eq_Icc_pi]
  exact Metric.isCompact_Icc_pi 2

/-- Convexity of $\Omega_1$. -/
theorem convex_omega1 : Convex ℝ omega1 := by
  rw [omega1_eq_Icc_pi]
  exact Metric.convex_Icc_pi 2

/-- Exact characterization of the interior of $\Omega_1$: $(0, 1)^2$. -/
@[simp, grind =]
theorem mem_interior_omega1_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior omega1 ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ y 1 ∈ Set.Ioo (0 : ℝ) 1}
  have hU_eq : U = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Ioo (0 : ℝ) 1 ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext y
    rfl
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hU_sub : U ⊆ omega1 := fun y hy ↦
    mem_omega1_iff.mpr ⟨Set.Ioo_subset_Icc_self hy.1, Set.Ioo_subset_Icc_self hy.2⟩
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hcoord : ∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
      let ei : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
      have hei_norm : ‖ei‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases i <;> simp [ei]
      have hei_i : ei i = 1 := by
        fin_cases i <;> simp [ei]
      have hplus : x + (ε / 2) • ei ∈ omega1 := by
        refine hball (Metric.mem_ball.mpr ?_)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          hei_norm, mul_one]
        linarith
      have hminus : x - (ε / 2) • ei ∈ omega1 := by
        refine hball (Metric.mem_ball.mpr ?_)
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity), hei_norm, mul_one]
        linarith
      rw [omega1_eq_Icc_pi] at hplus hminus
      have hp := hplus i
      have hm := hminus i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hei_i,
        mul_one] at hp hm
      exact ⟨by linarith [hm.1], by linarith [hp.2]⟩
    exact ⟨hcoord 0, hcoord 1⟩
  · intro hx
    exact interior_maximal hU_sub hU_open hx

/-- Nonemptiness of the interior of $\Omega_1$. -/
theorem nonempty_interior_omega1 : (interior omega1).Nonempty := by
  rw [omega1_eq_Icc_pi]
  exact Metric.nonempty_interior_Icc_pi 2

/-- Characterization of the boundary $\partial\Omega_1$. -/
@[simp, grind =]
theorem mem_frontier_omega1_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ frontier omega1 ↔
      x ∈ omega1 ∧ (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) := by
  rw [frontier, isCompact_omega1.isClosed.closure_eq, Set.mem_sdiff, mem_interior_omega1_iff]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    rw [mem_omega1_iff] at hx
    rcases hx with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    by_contra hnone
    push Not at hnone
    apply hnot
    exact ⟨⟨lt_of_le_of_ne h0l (Ne.symm hnone.1), lt_of_le_of_ne h0u hnone.2.1⟩,
      ⟨lt_of_le_of_ne h1l (Ne.symm hnone.2.2.1), lt_of_le_of_ne h1u hnone.2.2.2⟩⟩
  · rintro ⟨hx, hbd⟩
    refine ⟨hx, ?_⟩
    rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    rcases hbd with h | h | h | h <;> linarith

/-- $\Omega_1$ satisfies an interior cone condition (`LocalReproduction`). -/
theorem exists_hasInteriorConeCondition_omega1 :
    ∃ R > 0, ∃ θ ∈ Set.Ioo 0 (Real.pi / 2), Metric.HasInteriorConeCondition R θ omega1 := by
  rw [omega1_eq_Icc_pi]
  exact Metric.exists_hasInteriorConeCondition_Icc_pi 2

/-- $\Omega_1$ has area (Lebesgue measure) equal to $1$ (`main.tex:677`). -/
theorem volume_omega1_eq_one : MeasureTheory.volume omega1 = 1 := by
  have hpre : omega1 =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.Icc (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) := by
    ext x
    simp only [omega1_eq_Icc_pi, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
      Pi.le_def, Pi.zero_apply, Pi.one_apply]
    exact forall_and
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

/-- Radius $R_2 = \sqrt{4/(3\pi)}$ of the second experimental domain $\Omega_2$ (`main.tex:706`). -/
noncomputable def omega2Radius : ℝ :=
  Real.sqrt (4 / (3 * Real.pi))

/-- Definitional formula for `omega2Radius`. -/
theorem omega2Radius_def : omega2Radius = Real.sqrt (4 / (3 * Real.pi)) := by
  rfl

/-- Positivity of `omega2Radius`. -/
theorem omega2Radius_pos : 0 < omega2Radius := by
  rw [omega2Radius_def]
  exact Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos))

/-- Exact square `omega2Radius ^ 2 = 4 / (3 * Real.pi)`. -/
theorem omega2Radius_sq : omega2Radius ^ 2 = 4 / (3 * Real.pi) := by
  rw [omega2Radius_def]
  exact Real.sq_sqrt (div_nonneg (by norm_num) (mul_nonneg (by norm_num) Real.pi_pos.le))

/-- Second experimental domain $\Omega_2$ (`main.tex:706`):
$\max\bigl(\|\mathbf{x}\|_2 - R_2,\, R_2 - \|\mathbf{x} - R_2[1, -1]^T\|_\infty\bigr) \le 0$. -/
noncomputable def omega2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | max (‖x‖ - omega2Radius)
    (omega2Radius - ‖WithLp.toLp ⊤
      (fun i : Fin 2 ↦ x i - (omega2Radius • (![1, -1] : Fin 2 → ℝ)) i)‖) ≤ 0}

/-- Definitional formula for `omega2`. -/
theorem omega2_def :
    omega2 = {x : EuclideanSpace ℝ (Fin 2) | max (‖x‖ - omega2Radius)
      (omega2Radius - ‖WithLp.toLp ⊤
        (fun i : Fin 2 ↦ x i - (omega2Radius • (![1, -1] : Fin 2 → ℝ)) i)‖) ≤ 0} := by
  rfl

/-- Geometric characterization of $\Omega_2$ (`main.tex:708`): the closed disk of radius
$\sqrt{4/(3\pi)}$ with the open fourth quadrant deleted. -/
@[simp, grind =]
theorem mem_omega2_iff_disk_diff_quad4 {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ omega2 ↔ ‖x‖ ≤ omega2Radius ∧ (x 0 ≤ 0 ∨ 0 ≤ x 1) := by
  rw [omega2_def, Set.mem_ofPred_eq, max_le_iff, sub_nonpos, sub_nonpos]
  have hmax : ∀ hx : ‖x‖ ≤ omega2Radius,
      ‖WithLp.toLp ⊤ (fun i : Fin 2 ↦ x i - (omega2Radius • (![1, -1] : Fin 2 → ℝ)) i)‖ =
        max (omega2Radius - x 0) (omega2Radius + x 1) := fun hx ↦ by
    rw [norm_toLp_top_finTwo_eq_max]
    have hx0 : |x 0| ≤ omega2Radius := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans hx
    have hx1 : |x 1| ≤ omega2Radius := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 1).trans hx
    rcases abs_le.mp hx0 with ⟨hx0l, hx0u⟩
    rcases abs_le.mp hx1 with ⟨hx1l, hx1u⟩
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      mul_neg, sub_neg_eq_add]
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring_nf
  constructor
  · rintro ⟨hx, hinf⟩
    rw [hmax hx, le_max_iff] at hinf
    refine ⟨hx, ?_⟩
    rcases hinf with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨hx, hq⟩
    refine ⟨hx, ?_⟩
    rw [hmax hx, le_max_iff]
    rcases hq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- Compactness of $\Omega_2$. -/
theorem isCompact_omega2 : IsCompact omega2 := by
  have heq : omega2 = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) omega2Radius ∩
      ({x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} ∪ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1}) := by
    ext x
    simp [mem_omega2_iff_disk_diff_quad4, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  have hclosed0 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} :=
    isClosed_Iic.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hclosed1 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} :=
    isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) omega2Radius).inter_right
    (hclosed0.union hclosed1)

/-- The boundary $\partial\Omega_2$ is disjoint from the open fourth quadrant
$\{\mathbf{x} : x_0 > 0 \land x_1 < 0\}$. -/
theorem omega2_boundary_disjoint_open_quad4 :
    Disjoint (frontier omega2) {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 1 < 0} := by
  rw [Set.disjoint_left]
  intro x hx hq
  have hx_mem : x ∈ omega2 :=
    (frontier_subset_closure.trans_eq isCompact_omega2.isClosed.closure_eq) hx
  rw [mem_omega2_iff_disk_diff_quad4] at hx_mem
  rcases hx_mem.2 with h0 | h1
  · exact not_lt_of_ge h0 hq.1
  · exact not_lt_of_ge h1 hq.2

private noncomputable def rot90FinTwo :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun x ↦ WithLp.toLp 2 ![-x 1, x 0]
    invFun := fun x ↦ WithLp.toLp 2 ![x 1, -x 0]
    left_inv := fun x ↦ by
      ext i
      fin_cases i <;> simp
    right_inv := fun x ↦ by
      ext i
      fin_cases i <;> simp
    map_add' := fun x y ↦ by
      ext i
      fin_cases i <;> simp [add_comm]
    map_smul' := fun r x ↦ by
      ext i
      fin_cases i <;> simp [mul_neg]
    norm_map' := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change ‖-x 1‖ ^ 2 + ‖x 0‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
      simp only [norm_neg, Real.norm_eq_abs, sq_abs]
      ring }

private lemma rot90FinTwo_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    rot90FinTwo x 0 = -x 1 := rfl

private lemma rot90FinTwo_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    rot90FinTwo x 1 = x 0 := rfl

private lemma volume_coord_zero_eq_zero :
    MeasureTheory.volume {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
    ⇑(@MeasurableEquiv.finTwoArrow ℝ _) ∘ (@WithLp.ofLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving f MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} =
      f ⁻¹' (({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) := by
    ext x
    simp [f]
  have hmeas : MeasurableSet (({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    (MeasurableSet.singleton 0).prod MeasurableSet.univ
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, MeasureTheory.measure_singleton, zero_mul]

private lemma volume_coord_one_eq_zero :
    MeasureTheory.volume {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
    ⇑(@MeasurableEquiv.finTwoArrow ℝ _) ∘ (@WithLp.ofLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving f MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} =
      f ⁻¹' ((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ)) := by
    ext x
    simp [f]
  have hmeas : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ)) :=
    MeasurableSet.univ.prod (MeasurableSet.singleton 0)
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, MeasureTheory.measure_singleton, mul_zero]

/-- $\Omega_2$ has area (Lebesgue measure) equal to $1$ (`main.tex:708`). -/
theorem volume_omega2_eq_one : MeasureTheory.volume omega2 = 1 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 omega2Radius
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 = 0} ∪ {x | x 1 = 0}
  let Q1 : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ {x | 0 < x 0 ∧ 0 < x 1}
  let Q2 : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ {x | x 0 < 0 ∧ 0 < x 1}
  let Q3 : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ {x | x 0 < 0 ∧ x 1 < 0}
  let Q4 : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ {x | 0 < x 0 ∧ x 1 < 0}
  have hA_zero : MeasureTheory.volume A = 0 :=
    measure_union_null volume_coord_zero_eq_zero volume_coord_one_eq_zero
  have hB_vol : MeasureTheory.volume B = ENNReal.ofReal (4 / 3) := by
    dsimp [B]
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow omega2Radius_pos.le,
      ← ENNReal.ofReal_mul (pow_nonneg omega2Radius_pos.le 2), omega2Radius_sq]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  have hopen0_pos : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} :=
    (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet
  have hopen0_neg : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 < 0} :=
    (isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet
  have hopen1_pos : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} :=
    (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet
  have hopen1_neg : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 1 < 0} :=
    (isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hQ1_meas : MeasurableSet Q1 := hB_meas.inter (hopen0_pos.inter hopen1_pos)
  have hQ2_meas : MeasurableSet Q2 := hB_meas.inter (hopen0_neg.inter hopen1_pos)
  have hQ3_meas : MeasurableSet Q3 := hB_meas.inter (hopen0_neg.inter hopen1_neg)
  have hQ4_meas : MeasurableSet Q4 := hB_meas.inter (hopen0_pos.inter hopen1_neg)
  have hpre12 : rot90FinTwo ⁻¹' Q2 = Q1 := by
    ext x
    simp only [Set.mem_preimage, Q1, Q2, B, Metric.mem_closedBall, dist_zero_right,
      rot90FinTwo.norm_map, Set.mem_inter_iff, Set.mem_ofPred_eq, rot90FinTwo_apply_zero,
      rot90FinTwo_apply_one, neg_lt_zero, and_comm]
  have hpre23 : rot90FinTwo ⁻¹' Q3 = Q2 := by
    ext x
    simp only [Set.mem_preimage, Q2, Q3, B, Metric.mem_closedBall, dist_zero_right,
      rot90FinTwo.norm_map, Set.mem_inter_iff, Set.mem_ofPred_eq, rot90FinTwo_apply_zero,
      rot90FinTwo_apply_one, neg_lt_zero]
    tauto
  have hpre34 : rot90FinTwo ⁻¹' Q4 = Q3 := by
    ext x
    simp only [Set.mem_preimage, Q3, Q4, B, Metric.mem_closedBall, dist_zero_right,
      rot90FinTwo.norm_map, Set.mem_inter_iff, Set.mem_ofPred_eq, rot90FinTwo_apply_zero,
      rot90FinTwo_apply_one, neg_pos, and_comm]
  have hv12 : MeasureTheory.volume Q2 = MeasureTheory.volume Q1 := by
    rw [← hpre12, (rot90FinTwo.measurePreserving).measure_preimage hQ2_meas.nullMeasurableSet]
  have hv23 : MeasureTheory.volume Q3 = MeasureTheory.volume Q2 := by
    rw [← hpre23, (rot90FinTwo.measurePreserving).measure_preimage hQ3_meas.nullMeasurableSet]
  have hv34 : MeasureTheory.volume Q4 = MeasureTheory.volume Q3 := by
    rw [← hpre34, (rot90FinTwo.measurePreserving).measure_preimage hQ4_meas.nullMeasurableSet]
  have hd12 : Disjoint Q1 Q2 := Set.disjoint_left.mpr fun x h1 h2 ↦ h1.2.1.not_gt h2.2.1
  have hd13 : Disjoint Q1 Q3 := Set.disjoint_left.mpr fun x h1 h3 ↦ h1.2.1.not_gt h3.2.1
  have hd14 : Disjoint Q1 Q4 := Set.disjoint_left.mpr fun x h1 h4 ↦ h1.2.2.not_gt h4.2.2
  have hd23 : Disjoint Q2 Q3 := Set.disjoint_left.mpr fun x h2 h3 ↦ h2.2.2.not_gt h3.2.2
  have hd24 : Disjoint Q2 Q4 := Set.disjoint_left.mpr fun x h2 h4 ↦ h2.2.1.not_gt h4.2.1
  have hd34 : Disjoint Q3 Q4 := Set.disjoint_left.mpr fun x h3 h4 ↦ h3.2.1.not_gt h4.2.1
  have hB_diff_eq : B \ A = Q1 ∪ Q2 ∪ Q3 ∪ Q4 := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, A, Q1, Q2, Q3, Q4]
    constructor
    · rintro ⟨hxB, hxA⟩
      push Not at hxA
      rcases lt_or_gt_of_ne hxA.1 with h0 | h0 <;> rcases lt_or_gt_of_ne hxA.2 with h1 | h1
      · left; right; exact ⟨hxB, h0, h1⟩
      · left; left; right; exact ⟨hxB, h0, h1⟩
      · right; exact ⟨hxB, h0, h1⟩
      · left; left; left; exact ⟨hxB, h0, h1⟩
    · rintro (((h | h) | h) | h)
      · exact ⟨h.1, by rintro (h0 | h1) <;> linarith [h.2.1, h.2.2]⟩
      · exact ⟨h.1, by rintro (h0 | h1) <;> linarith [h.2.1, h.2.2]⟩
      · exact ⟨h.1, by rintro (h0 | h1) <;> linarith [h.2.1, h.2.2]⟩
      · exact ⟨h.1, by rintro (h0 | h1) <;> linarith [h.2.1, h.2.2]⟩
  have hsum4 : 4 * MeasureTheory.volume Q1 = ENNReal.ofReal (4 / 3) := by
    have hdiff : MeasureTheory.volume (B \ A) = ENNReal.ofReal (4 / 3) := by
      rw [measure_sdiff_null hA_zero, hB_vol]
    have hd12_3 : Disjoint (Q1 ∪ Q2) Q3 := hd13.union_left hd23
    have hd123_4 : Disjoint (Q1 ∪ Q2 ∪ Q3) Q4 := (hd14.union_left hd24).union_left hd34
    rw [hB_diff_eq, measure_union hd123_4 hQ4_meas, measure_union hd12_3 hQ3_meas,
      measure_union hd12 hQ2_meas, hv34, hv23, hv12] at hdiff
    rw [← hdiff]
    ring
  have homega2_eq : omega2 \ A = Q1 ∪ Q2 ∪ Q3 := by
    ext x
    simp only [Set.mem_sdiff, mem_omega2_iff_disk_diff_quad4, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, A, B, Q1, Q2, Q3, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨⟨hxB, hq⟩, hxA⟩
      push Not at hxA
      rcases lt_or_gt_of_ne hxA.1 with h0 | h0 <;> rcases lt_or_gt_of_ne hxA.2 with h1 | h1
      · right; exact ⟨hxB, h0, h1⟩
      · left; right; exact ⟨hxB, h0, h1⟩
      · exfalso; rcases hq with h0' | h1' <;> linarith
      · left; left; exact ⟨hxB, h0, h1⟩
    · rintro ((h | h) | h)
      · exact ⟨⟨h.1, Or.inr h.2.2.le⟩, by rintro (h0 | h1) <;> linarith [h.2.1, h.2.2]⟩
      · exact ⟨⟨h.1, Or.inl h.2.1.le⟩, by rintro (h0 | h1) <;> linarith [h.2.1, h.2.2]⟩
      · exact ⟨⟨h.1, Or.inl h.2.1.le⟩, by rintro (h0 | h1) <;> linarith [h.2.1, h.2.2]⟩
  have hQ1_eq : MeasureTheory.volume Q1 = ENNReal.ofReal (1 / 3) := by
    have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
    have h4top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hmul : 4 * ENNReal.ofReal (1 / 3) = ENNReal.ofReal (4 / 3) := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [← hmul] at hsum4
    exact (ENNReal.mul_right_inj h4 h4top).mp hsum4
  have hsum3 : MeasureTheory.volume Q1 + MeasureTheory.volume Q1 + MeasureTheory.volume Q1 =
      3 * MeasureTheory.volume Q1 := by ring
  rw [← measure_sdiff_null hA_zero, homega2_eq,
    measure_union (hd13.union_left hd23) hQ3_meas,
    measure_union hd12 hQ2_meas, hv23, hv12, hsum3, hQ1_eq,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end Domains

/-! ### 2. Test Functions $u_1, u_2, u_3, u_4$ and Rotation Matrix $R$ -/

section TestFunctions

/-- Center nodes $\mathbf{y}_1, \mathbf{y}_2, \mathbf{y}_3, \mathbf{y}_4 \in \Omega_1$
(`main.tex:685`). -/
noncomputable def testNodesY : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![66 / 100, 89 / 100]
  | ⟨1, _⟩ => WithLp.toLp 2 ![74 / 100, 2 / 100]
  | ⟨2, _⟩ => WithLp.toLp 2 ![9 / 100, 86 / 100]
  | ⟨3, _⟩ => WithLp.toLp 2 ![24 / 100, 8 / 100]

/-- Definitional formula for `testNodesY`. -/
theorem testNodesY_def :
    testNodesY = fun i : Fin 4 ↦
      match i with
      | ⟨0, _⟩ => WithLp.toLp 2 ![66 / 100, 89 / 100]
      | ⟨1, _⟩ => WithLp.toLp 2 ![74 / 100, 2 / 100]
      | ⟨2, _⟩ => WithLp.toLp 2 ![9 / 100, 86 / 100]
      | ⟨3, _⟩ => WithLp.toLp 2 ![24 / 100, 8 / 100] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- All four centers $\mathbf{y}_1, \dots, \mathbf{y}_4$ lie strictly inside $\Omega_1$. -/
theorem testNodesY_mem_interior_omega1 (i : Fin 4) :
    testNodesY i ∈ interior omega1 := by
  rw [mem_interior_omega1_iff]
  fin_cases i <;> simp [testNodesY_def] <;> constructor <;> norm_num

/-- Localization parameter $a = 1000$ (`main.tex:690`). -/
def testParamA : ℝ := 1000

/-- Definitional formula for `testParamA`. -/
theorem testParamA_def : testParamA = 1000 := by rfl

/-- First test function $u_1(\mathbf{x}) = \sum_{i=1}^{4} \frac{1}{1 + a\|\mathbf{x} -
\mathbf{y}_i\|_2^2}$ (`main.tex:679`). -/
noncomputable def testU1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 4, 1 / (1 + testParamA * ‖x - testNodesY i‖ ^ 2)

/-- Definitional formula for `testU1`. -/
theorem testU1_def (x : EuclideanSpace ℝ (Fin 2)) :
    testU1 x = ∑ i : Fin 4, 1 / (1 + testParamA * ‖x - testNodesY i‖ ^ 2) := by
  rfl

/-- Second test function $u_2(\mathbf{x}) = \sum_{i=1}^{4} \exp(-a\|\mathbf{x} -
\mathbf{y}_i\|_2^2)$ (`main.tex:683`). -/
noncomputable def testU2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 4, Real.exp (-testParamA * ‖x - testNodesY i‖ ^ 2)

/-- Definitional formula for `testU2`. -/
theorem testU2_def (x : EuclideanSpace ℝ (Fin 2)) :
    testU2 x = ∑ i : Fin 4, Real.exp (-testParamA * ‖x - testNodesY i‖ ^ 2) := by
  rfl

/-- Third test function $u_3(\mathbf{x}) = \ln(a\|\mathbf{x} + 0.01 \cdot \mathbf{1}\|_2^2) + 1$
(`main.tex:687`). -/
noncomputable def testU3 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (testParamA * ‖x + WithLp.toLp 2 ![1 / 100, 1 / 100]‖ ^ 2) + 1

/-- Definitional formula for `testU3`. -/
theorem testU3_def (x : EuclideanSpace ℝ (Fin 2)) :
    testU3 x = Real.log (testParamA * ‖x + WithLp.toLp 2 ![1 / 100, 1 / 100]‖ ^ 2) + 1 := by
  rfl

/-- Orthogonal rotation matrix $R = \frac{\sqrt{2}}{2}\begin{bmatrix}-1 & 1\\ -1 & -1\end{bmatrix}$
(`main.tex:702`). -/
noncomputable def rotMatR : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 2 / 2) • !![-1, 1; -1, -1]

/-- Definitional formula for `rotMatR`. -/
theorem rotMatR_def :
    rotMatR = (Real.sqrt 2 / 2) • !![-1, 1; -1, -1] := by
  rfl

/-- $R$ is orthogonal: $R R^T = I_2$ (`main.tex:702`). -/
theorem rotMatR_mul_transpose : rotMatR * rotMatRᵀ = 1 := by
  ext i j
  have hsq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith [show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) =
      (Real.sqrt 2 * Real.sqrt 2) / 4 by ring]
  fin_cases i <;> fin_cases j <;>
    simp [rotMatR_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [hsq]

/-- $R$ is a proper rotation: $\det R = 1$ (`main.tex:702`). -/
theorem det_rotMatR : rotMatR.det = 1 := by
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [rotMatR_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [hsq]

/-- Polar angle helper $\theta(\mathbf{x}) = \tan^{-1}\bigl(\frac{\mathbf{e}_2^T R \mathbf{x}}
{\mathbf{e}_1^T R \mathbf{x}}\bigr)$ (`main.tex:698`). -/
noncomputable def testTheta (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arctan ((rotMatR *ᵥ x.ofLp) 1 / (rotMatR *ᵥ x.ofLp) 0)

/-- Definitional formula for `testTheta`. -/
theorem testTheta_def (x : EuclideanSpace ℝ (Fin 2)) :
    testTheta x = Real.arctan ((rotMatR *ᵥ x.ofLp) 1 / (rotMatR *ᵥ x.ofLp) 0) := by
  rfl

/-- Fourth test function $u_4(\mathbf{x}) = \|\mathbf{x} - \mathbf{y}_0\|_2^\varrho
\sin\bigl(\tfrac{1}{2}\theta(\mathbf{x} - \mathbf{y}_0)\bigr)$ (`main.tex:694`). -/
noncomputable def testU4 (ϱ : ℝ) (y₀ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - y₀‖ ^ ϱ * Real.sin ((1 / 2 : ℝ) * testTheta (x - y₀))

/-- Definitional formula for `testU4`. -/
theorem testU4_def (ϱ : ℝ) (y₀ x : EuclideanSpace ℝ (Fin 2)) :
    testU4 ϱ y₀ x = ‖x - y₀‖ ^ ϱ * Real.sin ((1 / 2 : ℝ) * testTheta (x - y₀)) := by
  rfl

private lemma contDiff_norm_sq_sub (y : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖ ^ 2) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖ ^ 2) =
      fun x ↦ ⟪x - y, x - y⟫ := funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hfun]
  exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)

/-- $u_1$ is globally $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_testU1 : ContDiff ℝ ∞ testU1 := by
  have hfun : testU1 = fun x ↦ ∑ i : Fin 4, 1 / (1 + testParamA * ‖x - testNodesY i‖ ^ 2) :=
    funext testU1_def
  rw [hfun]
  refine ContDiff.sum fun i _ ↦ ?_
  refine contDiff_const.div (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq_sub _)))
    fun x ↦ ?_
  have hpos : 0 < 1 + testParamA * ‖x - testNodesY i‖ ^ 2 := by
    have : 0 ≤ testParamA := by norm_num [testParamA_def]
    positivity
  exact hpos.ne'

/-- $u_2$ is globally $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_testU2 : ContDiff ℝ ∞ testU2 := by
  have hfun : testU2 = fun x ↦ ∑ i : Fin 4, Real.exp (-testParamA * ‖x - testNodesY i‖ ^ 2) :=
    funext testU2_def
  rw [hfun]
  refine ContDiff.sum fun i _ ↦ ?_
  exact (contDiff_const.mul (contDiff_norm_sq_sub _)).exp

/-- $u_3$ is $C^\infty$ on $\Omega_1$ (the logarithmic singularity at $-0.01\cdot\mathbf{1}$ lies
strictly outside $\Omega_1$, `main.tex:690`). -/
theorem contDiffOn_testU3_omega1 : ContDiffOn ℝ ∞ testU3 omega1 := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 100, 1 / 100]
  have hfun : testU3 = fun x ↦ Real.log (testParamA * ‖x + c‖ ^ 2) + 1 := funext testU3_def
  rw [hfun]
  intro x hx
  rw [mem_omega1_iff] at hx
  have hx0 : 0 ≤ x 0 := hx.1.1
  have hnorm_pos : 0 < ‖x + c‖ := by
    have h0 : 1 / 100 ≤ (x + c) 0 := by
      simp [c]
      linarith
    exact lt_of_lt_of_le (by norm_num) (h0.trans (le_trans (le_abs_self _) (by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x + c) 0)))
  have harg_ne : testParamA * ‖x + c‖ ^ 2 ≠ 0 := by
    have ha : (0 : ℝ) < testParamA := by norm_num [testParamA_def]
    exact (mul_pos ha (pow_pos hnorm_pos 2)).ne'
  have hcd_sq : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z + c‖ ^ 2) := by
    simpa [sub_neg_eq_add] using contDiff_norm_sq_sub (-c)
  have hcd_arg : ContDiffAt ℝ ∞ (fun z ↦ testParamA * ‖z + c‖ ^ 2) x :=
    (contDiff_const.mul hcd_sq).contDiffAt
  exact ((hcd_arg.log harg_ne).add contDiffAt_const).contDiffWithinAt

/-- When $\varrho = 1$ and $\mathbf{y}_0 = \mathbf{0}$, $u_4$ is continuous at the origin. -/
theorem continuousAt_testU4_one_zero : ContinuousAt (testU4 1 0) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  rw [dist_zero_right] at hx
  have h0 : testU4 1 0 0 = 0 := by simp [testU4_def]
  rw [h0, dist_zero_right, testU4_def, sub_zero, Real.rpow_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (norm_nonneg x)]
  calc
    ‖x‖ * |Real.sin ((1 / 2 : ℝ) * testTheta x)| ≤ ‖x‖ * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (norm_nonneg x)
    _ < ε := by simpa using hx

/-- When $\varrho = 1$ and $\mathbf{y}_0 = \mathbf{0}$, $u_4$ fails to be differentiable at the
origin (`main.tex:798`). -/
theorem not_differentiableAt_testU4_one_zero : ¬ DifferentiableAt ℝ (testU4 1 0) 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    simp [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hline_eval : ∀ t : ℝ, testU4 1 0 (t • v) = |t| * Real.sin (Real.pi / 8) := fun t ↦ by
    rw [testU4_def, sub_zero, Real.rpow_one, norm_smul, hv_norm, mul_one, Real.norm_eq_abs]
    by_cases ht : t = 0
    · subst ht; simp
    · have hnum : (rotMatR *ᵥ (t • v).ofLp) 1 = t * (Real.sqrt 2 / 2) := by
        simp [rotMatR_def, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      have hden : (rotMatR *ᵥ (t • v).ofLp) 0 = t * (Real.sqrt 2 / 2) := by
        simp [rotMatR_def, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      have hden_ne : t * (Real.sqrt 2 / 2) ≠ 0 :=
        mul_ne_zero ht (div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num))
      have htheta : testTheta (t • v) = Real.pi / 4 := by
        rw [testTheta_def, hnum, hden, div_self hden_ne, Real.arctan_one]
      rw [htheta]
      ring_nf
  intro hdiff
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ testU4 1 0 (t • v)) 0 := by
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ t • v) 0 :=
      differentiableAt_id.smul_const v
    have hdiff0 : DifferentiableAt ℝ (testU4 1 0) ((0 : ℝ) • v) := by
      simpa [zero_smul] using hdiff
    exact hdiff0.comp 0 hline
  have hcomp' : DifferentiableAt ℝ (fun t : ℝ ↦ |t| * Real.sin (Real.pi / 8)) 0 :=
    hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hline_eval t).symm)
  have hsin_ne : Real.sin (Real.pi / 8) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have heq : (abs : ℝ → ℝ) =
        fun t : ℝ ↦ (|t| * Real.sin (Real.pi / 8)) / Real.sin (Real.pi / 8) :=
      funext fun t ↦ (mul_div_cancel_right₀ _ hsin_ne).symm
    rw [heq]
    exact hcomp'.div_const _
  exact not_differentiableAt_abs_zero habs

/-- When $\varrho = 3$ and $\mathbf{y}_0 = \mathbf{0}$, $u_4$ is Fréchet differentiable at the
origin with derivative `0` (`main.tex:807`). -/
theorem hasFDerivAt_testU4_three_zero :
    HasFDerivAt (testU4 3 0) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt_pos.mpr hε)]
    with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h0 : testU4 3 0 0 = 0 := by simp [testU4_def]
  rw [zero_add, h0, sub_zero, zero_apply, sub_zero, testU4_def, sub_zero,
    Real.norm_eq_abs, abs_mul]
  have hrpow : |(‖x‖ : ℝ) ^ (3 : ℝ)| = ‖x‖ ^ 3 := by
    norm_cast
    exact abs_of_nonneg (pow_nonneg (norm_nonneg x) 3)
  rw [hrpow]
  calc
    ‖x‖ ^ 3 * |Real.sin ((1 / 2 : ℝ) * testTheta x)|
        ≤ ‖x‖ ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg (norm_nonneg x) 3)
    _ = ‖x‖ * (‖x‖ * ‖x‖) := by ring
    _ ≤ ‖x‖ * (Real.sqrt ε * Real.sqrt ε) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hx.le hx.le (norm_nonneg x) (Real.sqrt_nonneg ε)) (norm_nonneg x)
    _ = ε * ‖x‖ := by rw [Real.mul_self_sqrt hε.le, mul_comm]

/-- When $\varrho = 3$ and $\mathbf{y}_0 = \mathbf{0}$, $u_4$ is differentiable at the origin
(`main.tex:807`), contrasting `not_differentiableAt_testU4_one_zero`. -/
theorem differentiableAt_testU4_three_zero : DifferentiableAt ℝ (testU4 3 0) 0 :=
  hasFDerivAt_testU4_three_zero.differentiableAt

/-- **One-sided neighbor selection on $\Omega_2$ (`main.tex:713`)**: if
$\mathbf{x}_k \ne \mathbf{0}$ and every neighbor $\mathbf{x}_{k,j}$ lies in the closed half-space
$\langle \mathbf{x}_{k,j}, \mathbf{x}_k \rangle \ge 0$, then every point in
$\mathrm{convexHull}(\mathcal{N}_{k,n})$ satisfies $\langle \mathbf{y}, \mathbf{x}_k \rangle \ge 0$
and the singularity $\mathbf{0}$ cannot lie in the interior of
$\mathrm{convexHull}(\mathcal{N}_{k,n})$ (it lies either on the boundary or outside). -/
theorem origin_not_mem_interior_convexHull_of_inner_nonneg {n : ℕ}
    {xCenter : EuclideanSpace ℝ (Fin 2)} (hx : xCenter ≠ 0)
    {xLoc : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hinner : ∀ j : Fin n, 0 ≤ ⟪xLoc j, xCenter⟫) :
    (∀ y ∈ convexHull ℝ (Set.range xLoc), 0 ≤ ⟪y, xCenter⟫) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ interior (convexHull ℝ (Set.range xLoc)) := by
  have hconv_half : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ ⟪y, xCenter⟫} := by
    intro y hy z hz a b ha hb _
    simp only [Set.mem_ofPred_eq, inner_add_left, inner_smul_left, conj_trivial]
    exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)
  have hsub : convexHull ℝ (Set.range xLoc) ⊆
      {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ ⟪y, xCenter⟫} := by
    refine convexHull_min ?_ hconv_half
    rintro _ ⟨j, rfl⟩
    exact hinner j
  refine ⟨fun y hy ↦ hsub hy, fun h0 ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hnorm : 0 < ‖xCenter‖ := norm_pos_iff.mpr hx
  let w : EuclideanSpace ℝ (Fin 2) := (-(δ / (2 * ‖xCenter‖))) • xCenter
  have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity)]
    calc
      δ / (2 * ‖xCenter‖) * ‖xCenter‖ = δ / 2 := by field_simp [hnorm.ne']
      _ < δ := by linarith
  have hw_nonneg : 0 ≤ ⟪w, xCenter⟫ := hsub (hball hw_ball)
  have hw_neg : ⟪w, xCenter⟫ < 0 := by
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    have hpos : 0 < δ / (2 * ‖xCenter‖) * ‖xCenter‖ ^ 2 := by positivity
    linarith
  linarith

end TestFunctions

/-! ### 3. Experimental Parameters, Tolerances, and Decay Normalization -/

section Parameters

/-- Polyharmonic order $\rho = 3$ used in all Section 8 experiments (`main.tex:715`). -/
def expRho : ℕ := 3

/-- Definitional formula for `expRho`. -/
theorem expRho_def : expRho = 3 := by rfl

/-- Stencil size $n = 2 M_{d, m}$ used in Section 8 (`main.tex:715`). -/
def expStencilSize (d m : ℕ) : ℕ := 2 * multiIndexCount d m

/-- Definitional formula for `expStencilSize`. -/
theorem expStencilSize_def (d m : ℕ) : expStencilSize d m = 2 * multiIndexCount d m := by rfl

/-- Perturbation parameter $\vartheta = 10^{-3}$ in Algorithm 2 (`main.tex:715`). -/
noncomputable def expPerturb : ℝ := (10 : ℝ) ^ (-3 : ℤ)

/-- Definitional formula for `expPerturb`. -/
theorem expPerturb_def : expPerturb = (10 : ℝ) ^ (-3 : ℤ) := by rfl

/-- Edge-length threshold parameter $\zeta = 0.25$ in Algorithm 2 (`main.tex:715`). -/
noncomputable def expZeta : ℝ := 1 / 4

/-- Definitional formula for `expZeta`. -/
theorem expZeta_def : expZeta = 1 / 4 := by rfl

/-- Maximum refinement level $l_{\max} = 100$ (`main.tex:788`). -/
def expMaxLevels : ℕ := 100

/-- Definitional formula for `expMaxLevels`. -/
theorem expMaxLevels_def : expMaxLevels = 100 := by rfl

/-- Log-equispaced refinement indicator tolerances $\varepsilon_k = 10^{-4 + k/5}$ for
$k \in \{0, \dots, 10\}$ (`main.tex:715, 753`). -/
noncomputable def expTol (k : Fin 11) : ℝ :=
  (10 : ℝ) ^ (-4 + (k : ℝ) / 5)

/-- Definitional formula for `expTol`. -/
theorem expTol_def (k : Fin 11) : expTol k = (10 : ℝ) ^ (-4 + (k : ℝ) / 5) := by rfl

/-- Every experimental tolerance is strictly positive. -/
theorem expTol_pos (k : Fin 11) : 0 < expTol k := by
  rw [expTol_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- The tolerance schedule `expTol` is strictly increasing in `k`. -/
theorem expTol_strictMono : StrictMono expTol := by
  intro a b hab
  rw [expTol_def, expTol_def]
  refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  linarith

/-- Base-10 logarithm of `expTol k` equals `-4 + k / 5` (`main.tex:753`). -/
theorem log10_expTol (k : Fin 11) : Real.logb 10 (expTol k) = -4 + (k : ℝ) / 5 := by
  rw [expTol_def, Real.logb_rpow (by norm_num) (by norm_num)]

/-- All Section 8 choices $m \in \{2, 3, 4\}$ and $\mu \in \{1, 2\}$ satisfy Condition 1 for
both degree $m$ and $m + \mu$ with $\rho = 3$, and `multiIndexCount d m ≤ expStencilSize d m`. -/
theorem isCondition1_expParams {d m μ : ℕ} (hm : m ∈ Set.Icc 2 4) (hμ : μ ∈ Set.Icc 1 2) :
    IsCondition1 expRho m ∧ IsCondition1 expRho (m + μ) ∧
      multiIndexCount d m ≤ expStencilSize d m := by
  have hm2 : 2 ≤ m := hm.1
  have hμ1 : 1 ≤ μ := hμ.1
  refine ⟨?_, ?_, ?_⟩
  · rw [isCondition1_iff, expRho_def]
    exact ⟨by decide, by decide, by omega⟩
  · rw [isCondition1_iff, expRho_def]
    exact ⟨by decide, by decide, by omega⟩
  · rw [expStencilSize_def]
    omega

/-- Normalized matrix-inverse entry plotted in Section 8.1.1 (`main.tex:728`):
$[(G_n D_{n,m})^{-1}]_{ki} / \max_j |[(G_n D_{n,m})^{-1}]_{kj}|$. -/
noncomputable def normalizedInvEntry {N : ℕ} (G D : Matrix (Fin N) (Fin N) ℝ)
    (k i : Fin N) : ℝ :=
  |((G * D)⁻¹) k i| / sSup (Set.range fun j : Fin N ↦ |((G * D)⁻¹) k j|)

/-- Definitional formula for `normalizedInvEntry`. -/
theorem normalizedInvEntry_def {N : ℕ} (G D : Matrix (Fin N) (Fin N) ℝ) (k i : Fin N) :
    normalizedInvEntry G D k i =
      |((G * D)⁻¹) k i| / sSup (Set.range fun j : Fin N ↦ |((G * D)⁻¹) k j|) := by
  rfl

/-- Nonnegativity of `normalizedInvEntry`. -/
theorem normalizedInvEntry_nonneg {N : ℕ} (G D : Matrix (Fin N) (Fin N) ℝ) (k i : Fin N) :
    0 ≤ normalizedInvEntry G D k i := by
  rw [normalizedInvEntry_def]
  exact div_nonneg (abs_nonneg _)
    (Real.sSup_nonneg (by rintro _ ⟨j, rfl⟩; exact abs_nonneg _))

/-- Row-max normalization bound `normalizedInvEntry G D k i ≤ 1` (`main.tex:728`). -/
theorem normalizedInvEntry_le_one {N : ℕ} (G D : Matrix (Fin N) (Fin N) ℝ) (k i : Fin N) :
    normalizedInvEntry G D k i ≤ 1 := by
  rw [normalizedInvEntry_def]
  refine div_le_one_of_le₀ ?_ (Real.sSup_nonneg (by rintro _ ⟨j, rfl⟩; exact abs_nonneg _))
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)

/-- Whenever `G` and `D` are invertible and `N ≥ 1`, every row `k` attains the normalized maximum
value `1`. -/
theorem exists_normalizedInvEntry_eq_one_of_isUnit {N : ℕ} [NeZero N]
    {G D : Matrix (Fin N) (Fin N) ℝ} (hG : IsUnit G) (hD : IsUnit D) (k : Fin N) :
    ∃ i : Fin N, normalizedInvEntry G D k i = 1 := by
  let M := (G * D)⁻¹
  have hGD : IsUnit (G * D) := hG.mul hD
  let S : Finset ℝ := Finset.univ.image fun j : Fin N ↦ |M k j|
  have hSne : S.Nonempty := ⟨|M k 0|, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩
  have hS_eq : Set.range (fun j : Fin N ↦ |M k j|) = (S : Set ℝ) := by
    ext r
    simp [S]
  have hsSup_mem : sSup (Set.range fun j : Fin N ↦ |M k j|) ∈ S := by
    rw [hS_eq]
    have hmax : sSup (S : Set ℝ) = S.max' hSne :=
      le_antisymm (csSup_le hSne fun x hx ↦ S.le_max' x hx)
        (le_csSup S.finite_toSet.bddAbove (S.max'_mem hSne))
    rw [hmax]
    exact S.max'_mem hSne
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hsSup_mem
  have hrow_ne : ∃ j : Fin N, M k j ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hmul : (M * (G * D)) k k = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, zero_mul]
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hGD), Matrix.one_apply_eq]
      at hmul
    exact one_ne_zero hmul
  obtain ⟨j₀, hj₀⟩ := hrow_ne
  have hden_pos : 0 < sSup (Set.range fun j : Fin N ↦ |M k j|) :=
    lt_of_lt_of_le (abs_pos.mpr hj₀)
      (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self j₀))
  refine ⟨i, ?_⟩
  rw [normalizedInvEntry_def]
  change |M k i| / sSup (Set.range fun j : Fin N ↦ |M k j|) = 1
  rw [hi, div_self hden_pos.ne']

/-- Characteristic-spacing weighted decay average (`main.tex:732`):
$\frac{\sum_{k=1}^{N} h_{k,n} \omega_k(\chi)}{\sum_{k=1}^{N} h_{k,n}}$. -/
noncomputable def weightedDecayAverage {N : ℕ} (hVec wVec : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, hVec k * wVec k) / (∑ k : Fin N, hVec k)

/-- Definitional formula for `weightedDecayAverage`. -/
theorem weightedDecayAverage_def {N : ℕ} (hVec wVec : Fin N → ℝ) :
    weightedDecayAverage hVec wVec = (∑ k : Fin N, hVec k * wVec k) / (∑ k : Fin N, hVec k) := by
  rfl

/-- Nonnegativity of `weightedDecayAverage` when spacings and curves are nonnegative. -/
theorem weightedDecayAverage_nonneg {N : ℕ} {hVec wVec : Fin N → ℝ}
    (hh : ∀ k, 0 ≤ hVec k) (hw : ∀ k, 0 ≤ wVec k) :
    0 ≤ weightedDecayAverage hVec wVec := by
  rw [weightedDecayAverage_def]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hh k) (hw k))
    (Finset.sum_nonneg fun k _ ↦ hh k)

/-- Convex-combination upper bound `weightedDecayAverage hVec wVec ≤ 1` when `0 ≤ hVec` and
`wVec k ≤ 1` (`main.tex:732`, Fig. 2). -/
theorem weightedDecayAverage_le_one {N : ℕ} {hVec wVec : Fin N → ℝ}
    (hh : ∀ k, 0 ≤ hVec k) (hw : ∀ k, wVec k ≤ 1) :
    weightedDecayAverage hVec wVec ≤ 1 := by
  rw [weightedDecayAverage_def]
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun k _ ↦ hh k)
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_of_le_one_right (hh k) (hw k)

/-- Each nodewise ratio is bounded above by `errorRatio` (`main.tex:766`). -/
theorem apply_le_errorRatio {N : ℕ} (tol : ℝ) (uExact uApprox uRef : Fin N → ℝ) (k : Fin N) :
    |uExact k - uApprox k| / max tol (uRef k) ≤ errorRatio tol uExact uApprox uRef := by
  rw [errorRatio_def]
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self k)

/-- For the ideal forward-error indicator `uRef k = |uExact k - uApprox k|`, the error ratio is
at most `1` (`main.tex:768`). -/
theorem errorRatio_fe_le_one {N : ℕ} (tol : ℝ) (uExact uApprox : Fin N → ℝ) :
    errorRatio tol uExact uApprox (fun k ↦ |uExact k - uApprox k|) ≤ 1 := by
  rw [← idealForwardErrorVec_def]
  exact errorRatio_idealForwardErrorVec_le_one tol uExact uApprox

end Parameters

/-! ### 4. Non-Vacuity 2D Stencil and Global Collocation Witness -/

section NonVacuity2D

/-- Invertibility of the shifted saddle-point matrix `S_{k, 6, 2}` for
`RadialBasis.sixPointStencilFinTwo` at any center `xCenter : EuclideanSpace ℝ (Fin 2)` with `ρ = 3`
and `m = 2`. -/
theorem isUnit_shiftedSaddleMatrix_sixPoint (xCenter : EuclideanSpace ℝ (Fin 2)) :
    IsUnit (shiftedSaddleMatrix 2 3 2 xCenter RadialBasis.sixPointStencilFinTwo) := by
  have h1 : IsCondition1 3 2 := by
    rw [isCondition1_iff]
    exact ⟨by decide, by decide, by decide⟩
  rw [isUnit_shiftedSaddleMatrix_iff h1 RadialBasis.injective_sixPointStencilFinTwo]
  exact RadialBasis.isPolyUnisolventOn_sixPoint_fin_two_deg_two

/-- Scaled and shifted copy of `RadialBasis.sixPointStencilFinTwo` inside $\Omega_1$:
$\mathbf{x}_j = (\tfrac{1}{2}, \tfrac{1}{2}) + \tfrac{1}{4}\mathbf{s}_j \in \Omega_1$. -/
noncomputable def sixPointScaledInOmega1 (j : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2] + (1 / 4 : ℝ) • RadialBasis.sixPointStencilFinTwo j

/-- Definitional formula for `sixPointScaledInOmega1`. -/
theorem sixPointScaledInOmega1_def (j : Fin 6) :
    sixPointScaledInOmega1 j =
      WithLp.toLp 2 ![1 / 2, 1 / 2] + (1 / 4 : ℝ) • RadialBasis.sixPointStencilFinTwo j := by
  rfl

/-- Every node of `sixPointScaledInOmega1` lies in $\Omega_1$. -/
theorem sixPointScaledInOmega1_mem_omega1 (j : Fin 6) :
    sixPointScaledInOmega1 j ∈ omega1 := by
  rw [mem_omega1_iff, sixPointScaledInOmega1_def, RadialBasis.sixPointStencilFinTwo_def]
  fin_cases j <;> simp <;> norm_num

/-- Invertibility of `shiftedSaddleMatrix` on `sixPointScaledInOmega1`, proved via
`RadialBasis.isUnit_phsSaddleMatrix_sixPoint_fin_two_deg_two` and
`isUnit_phsSaddleMatrix_smul_of_odd`. -/
theorem isUnit_shiftedSaddleMatrix_sixPointScaledInOmega1 :
    IsUnit (shiftedSaddleMatrix 2 3 2 (WithLp.toLp 2 ![1 / 2, 1 / 2]) sixPointScaledInOmega1) := by
  have hsmul : IsUnit (RadialBasis.phsSaddleMatrix 2 3 2
      (fun j ↦ (1 / 4 : ℝ) • RadialBasis.sixPointStencilFinTwo j)) :=
    (RadialBasis.isUnit_phsSaddleMatrix_smul_of_odd (by decide : Odd 3)
      (by norm_num : (0 : ℝ) < 1 / 4)).mpr
      RadialBasis.isUnit_phsSaddleMatrix_sixPoint_fin_two_deg_two
  let e := Equiv.sumCongr (Equiv.refl (Fin 6)) (gradedMultiIndexEquiv 2 2)
  rw [shiftedSaddleMatrix_eq_reindex, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_submatrix_equiv_self e, ← Matrix.isUnit_iff_isUnit_det]
  simpa [sixPointScaledInOmega1_def] using hsmul

/-- Six-node 2D collocation stencil in $\Omega_1$ centered at $(1/2, 1/2)$ with five boundary
anchors $(1, 1/2), (0, 1/2), (1/2, 1), (1/2, 0), (1, 1)$ on $\partial\Omega_1$. -/
noncomputable def sixPointInOmega1 : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![1 / 2, 1 / 2]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, 1 / 2]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1 / 2]
  | ⟨3, _⟩ => WithLp.toLp 2 ![1 / 2, 1]
  | ⟨4, _⟩ => WithLp.toLp 2 ![1 / 2, 0]
  | ⟨5, _⟩ => WithLp.toLp 2 ![1, 1]

/-- Definitional characterization of `sixPointInOmega1`. -/
theorem sixPointInOmega1_def :
    sixPointInOmega1 = fun j : Fin 6 ↦
      match j with
      | ⟨0, _⟩ => WithLp.toLp 2 ![1 / 2, 1 / 2]
      | ⟨1, _⟩ => WithLp.toLp 2 ![1, 1 / 2]
      | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1 / 2]
      | ⟨3, _⟩ => WithLp.toLp 2 ![1 / 2, 1]
      | ⟨4, _⟩ => WithLp.toLp 2 ![1 / 2, 0]
      | ⟨5, _⟩ => WithLp.toLp 2 ![1, 1] := by
  ext j i
  fin_cases j <;> fin_cases i <;> rfl

/-- Injectivity of `sixPointInOmega1`. -/
theorem injective_sixPointInOmega1 : Function.Injective sixPointInOmega1 := by
  intro a b hab
  have h0 : sixPointInOmega1 a 0 = sixPointInOmega1 b 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
  have h1 : sixPointInOmega1 a 1 = sixPointInOmega1 b 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
  fin_cases a <;> fin_cases b <;> simp [sixPointInOmega1] at h0 h1 ⊢

/-- All six nodes of `sixPointInOmega1` lie in $\Omega_1$. -/
theorem sixPointInOmega1_mem_omega1 (j : Fin 6) : sixPointInOmega1 j ∈ omega1 := by
  rw [mem_omega1_iff]
  fin_cases j <;> simp [sixPointInOmega1] <;> norm_num

/-- Node `0` of `sixPointInOmega1` lies in `interior omega1`. -/
theorem sixPointInOmega1_zero_mem_interior_omega1 :
    sixPointInOmega1 0 ∈ interior omega1 := by
  rw [mem_interior_omega1_iff]
  simp [sixPointInOmega1]
  norm_num

/-- All five boundary nodes `j ≠ 0` of `sixPointInOmega1` lie on `frontier omega1`. -/
theorem sixPointInOmega1_mem_frontier_omega1 {j : Fin 6} (hj : j ≠ 0) :
    sixPointInOmega1 j ∈ frontier omega1 := by
  rw [mem_frontier_omega1_iff]
  refine ⟨sixPointInOmega1_mem_omega1 j, ?_⟩
  fin_cases j
  · exact absurd rfl hj
  · right; left; simp [sixPointInOmega1]
  · left; simp [sixPointInOmega1]
  · right; right; right; simp [sixPointInOmega1]
  · right; right; left; simp [sixPointInOmega1]
  · right; left; simp [sixPointInOmega1]

/-- Quadratic unisolvency (`m = 2`, `d = 2`) of `sixPointInOmega1`. -/
theorem isPolyUnisolventOn_sixPointInOmega1 :
    RadialBasis.IsPolyUnisolventOn 2 2 sixPointInOmega1 := by
  let xCenter := sixPointInOmega1 0
  rw [← isPolyUnisolventOn_sub_const xCenter sixPointInOmega1]
  intro p hp hvan
  let a : MvPolynomial.PrincipalLattice 2 2 → ℝ :=
    (RadialBasis.euclideanPolyBasis 2 2).repr ⟨p, hp⟩
  have hp_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      p z = ∑ α : MvPolynomial.PrincipalLattice 2 2,
        a α * RadialBasis.euclideanMonomial 2 α.1 z := fun z ↦ by
    have hrepr := congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace 2 2))
      ((RadialBasis.euclideanPolyBasis 2 2).sum_repr ⟨p, hp⟩)
    simpa only [Submodule.subtype_apply, map_sum, map_smul, RadialBasis.coe_euclideanPolyBasis,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hrepr z).symm
  let α00 : MvPolynomial.PrincipalLattice 2 2 := ⟨![0, 0], by decide⟩
  let α10 : MvPolynomial.PrincipalLattice 2 2 := ⟨![1, 0], by decide⟩
  let α01 : MvPolynomial.PrincipalLattice 2 2 := ⟨![0, 1], by decide⟩
  let α20 : MvPolynomial.PrincipalLattice 2 2 := ⟨![2, 0], by decide⟩
  let α11 : MvPolynomial.PrincipalLattice 2 2 := ⟨![1, 1], by decide⟩
  let α02 : MvPolynomial.PrincipalLattice 2 2 := ⟨![0, 2], by decide⟩
  have huniv : (Finset.univ : Finset (MvPolynomial.PrincipalLattice 2 2)) =
      {α00, α10, α01, α20, α11, α02} := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsum : α.1 0 + α.1 1 ≤ 2 := by simpa [Fin.sum_univ_two] using α.2
    have h0 : α.1 0 ≤ 2 := by omega
    have h1 : α.1 1 ≤ 2 := by omega
    interval_cases hα0 : α.1 0 <;> interval_cases hα1 : α.1 1 <;> try omega
    · left; ext j; fin_cases j <;> simp [α00, hα0, hα1]
    · right; right; left; ext j; fin_cases j <;> simp [α01, hα0, hα1]
    · right; right; right; right; right; ext j; fin_cases j <;> simp [α02, hα0, hα1]
    · right; left; ext j; fin_cases j <;> simp [α10, hα0, hα1]
    · right; right; right; right; left; ext j; fin_cases j <;> simp [α11, hα0, hα1]
    · right; right; right; left; ext j; fin_cases j <;> simp [α20, hα0, hα1]
  have hp_expand : ∀ z : EuclideanSpace ℝ (Fin 2),
      p z = a α00 + a α10 * z 0 + a α01 * z 1 + a α20 * (z 0) ^ 2 +
        a α11 * (z 0 * z 1) + a α02 * (z 1) ^ 2 := fun z ↦ by
    rw [hp_eq z, huniv]
    have hne : α00 ≠ α10 ∧ α00 ≠ α01 ∧ α00 ≠ α20 ∧ α00 ≠ α11 ∧ α00 ≠ α02 ∧
        α10 ≠ α01 ∧ α10 ≠ α20 ∧ α10 ≠ α11 ∧ α10 ≠ α02 ∧
        α01 ≠ α20 ∧ α01 ≠ α11 ∧ α01 ≠ α02 ∧
        α20 ≠ α11 ∧ α20 ≠ α02 ∧ α11 ≠ α02 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;>
        have h0 := congrFun (congrArg Subtype.val h) 0 <;>
        have h1 := congrFun (congrArg Subtype.val h) 1 <;>
        simp [α00, α10, α01, α20, α11, α02] at h0 h1
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne, or_self,
      not_false_eq_true, Finset.sum_singleton, RadialBasis.euclideanMonomial_def,
      Fin.prod_univ_two, α00, α10, α01, α20, α11, α02, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h0 := (hp_expand (sixPointInOmega1 0 - xCenter)).symm.trans (hvan 0)
  have h1 := (hp_expand (sixPointInOmega1 1 - xCenter)).symm.trans (hvan 1)
  have h2 := (hp_expand (sixPointInOmega1 2 - xCenter)).symm.trans (hvan 2)
  have h3 := (hp_expand (sixPointInOmega1 3 - xCenter)).symm.trans (hvan 3)
  have h4 := (hp_expand (sixPointInOmega1 4 - xCenter)).symm.trans (hvan 4)
  have h5 := (hp_expand (sixPointInOmega1 5 - xCenter)).symm.trans (hvan 5)
  simp only [xCenter, sixPointInOmega1, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 h2 h3 h4 h5
  have ha00 : a α00 = 0 := by linarith
  have ha10 : a α10 = 0 := by linarith
  have ha01 : a α01 = 0 := by linarith
  have ha20 : a α20 = 0 := by linarith
  have ha11 : a α11 = 0 := by linarith
  have ha02 : a α02 = 0 := by linarith
  ext z
  rw [hp_expand z, ha00, ha10, ha01, ha20, ha11, ha02]
  simp

/-- Invertibility of the shifted saddle-point matrix `S_{k, 6, 2}` on `sixPointInOmega1`. -/
theorem isUnit_shiftedSaddleMatrix_sixPointInOmega1 (xCenter : EuclideanSpace ℝ (Fin 2)) :
    IsUnit (shiftedSaddleMatrix 2 3 2 xCenter sixPointInOmega1) := by
  have h1 : IsCondition1 3 2 := by
    rw [isCondition1_iff]
    exact ⟨by decide, by decide, by decide⟩
  rw [isUnit_shiftedSaddleMatrix_iff h1 injective_sixPointInOmega1]
  exact isPolyUnisolventOn_sixPointInOmega1

/-- Operator coefficient family on `sixPointInOmega1`: Laplace at interior node `0`, Dirichlet
identity at boundary nodes `1..5`. -/
noncomputable def sixPointCollocCoeff (α : Fin 2 → ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ∃ k : Fin 6, k = 0 ∧ sixPointInOmega1 k = x then laplaceCoeff 2 α x else dirichletCoeff 2 α x

/-- Definitional formula for `sixPointCollocCoeff`. -/
theorem sixPointCollocCoeff_def (α : Fin 2 → ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    sixPointCollocCoeff α x =
      if ∃ k : Fin 6, k = 0 ∧ sixPointInOmega1 k = x then laplaceCoeff 2 α x
      else dirichletCoeff 2 α x := by
  rfl

/-- Global $6 \times 6$ collocation matrix $D_{6,2}$ for the Poisson–Dirichlet witness on
`sixPointInOmega1` (`ρ = 3, m = 2`). -/
noncomputable def sixPointCollocMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  globalCollocMatrix (ρ := 3) (m := 2) sixPointCollocCoeff sixPointInOmega1 (fun _ j ↦ j)

/-- Definitional formula for `sixPointCollocMatrix`. -/
theorem sixPointCollocMatrix_def :
    sixPointCollocMatrix =
      globalCollocMatrix (ρ := 3) (m := 2) sixPointCollocCoeff sixPointInOmega1
        (fun _ j ↦ j) := by
  rfl

/-- **Global 2D collocation invertibility witness**: the $6 \times 6$ Poisson–Dirichlet global
collocation matrix `sixPointCollocMatrix` (`D_{6,2}` on `sixPointInOmega1` with interior Laplace
at `(1/2, 1/2)` and boundary Dirichlet at the 5 nodes on `frontier omega1`) is invertible
(`IsUnit`), with diagonal entry `(0, 0)` equal to `-16`. -/
theorem isUnit_sixPointCollocMatrix : IsUnit sixPointCollocMatrix := by
  have hunit_phs : ∀ k : Fin 6,
      IsUnit (RadialBasis.phsSaddleMatrix 2 3 2
        (fun a ↦ sixPointInOmega1 a - sixPointInOmega1 k)) :=
    fun k ↦ (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (by norm_num) (by norm_num)
      fun a b hab ↦ injective_sixPointInOmega1 (sub_left_inj.mp hab)).mpr
      ((isPolyUnisolventOn_sub_const (sixPointInOmega1 k) sixPointInOmega1).mpr
        isPolyUnisolventOn_sixPointInOmega1)
  have hc_eq : sixPointCollocCoeff = fun α x ↦
      if ∃ k : Fin 6, k = 0 ∧ sixPointInOmega1 k = x then laplaceCoeff 2 α x
      else dirichletCoeff 2 α x :=
    funext₂ sixPointCollocCoeff_def
  have hW_eq : (fun k i : Fin 6 ↦ ∑ j : Fin 6,
      if j = i then RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1
        (sixPointInOmega1 k) j else 0) =
      fun k i ↦ RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1
        (sixPointInOmega1 k) i := by
    ext k i
    simp
  have hglob : sixPointCollocMatrix =
      RadialBasis.rbfFdGlobalMatrix (fun k : Fin 6 ↦ k = 0)
        (fun k i ↦ RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1
          (sixPointInOmega1 k) i) := by
    rw [sixPointCollocMatrix_def, hc_eq]
    have heq := globalCollocMatrix_eq_rbfFdGlobalMatrix (d := 2) (m := 2) (N := 6) (n := 6)
      le_rfl (fun k : Fin 6 ↦ k = 0) injective_sixPointInOmega1 (fun _ j ↦ j)
      hunit_phs (fun k _ ↦ ⟨k, rfl⟩)
    dsimp only at heq
    rw [heq, hW_eq]
  let z₀ := sixPointInOmega1 0
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    1 - 4 * shiftedMonomial z₀ ![2, 0] x - 4 * shiftedMonomial z₀ ![0, 2] x +
      4 * shiftedMonomial z₀ ![1, 1] x
  have hp_mem : p ∈ RadialBasis.euclideanPolySubspace 2 2 := by
    have hsm : ∀ (α : Fin 2 → ℕ), ∑ j : Fin 2, α j ≤ 2 →
        shiftedMonomial z₀ α ∈ RadialBasis.euclideanPolySubspace 2 2 := fun α hα ↦ by
      have hfn : shiftedMonomial z₀ α =
          fun x ↦ RadialBasis.euclideanMonomial 2 α
            (LinearMap.id (R := ℝ) x + (-z₀)) := funext fun x ↦ by
        rw [shiftedMonomial_apply, RadialBasis.euclideanMonomial_def]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [sub_eq_add_neg]
      rw [hfn]
      exact RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace
        (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace hα) (LinearMap.id (R := ℝ)) (-z₀)
    let V := RadialBasis.euclideanPolySubspace 2 2
    have hfun : p = (fun _ ↦ (1 : ℝ)) -
        (4 : ℝ) • shiftedMonomial z₀ ![2, 0] -
        (4 : ℝ) • shiftedMonomial z₀ ![0, 2] +
        (4 : ℝ) • shiftedMonomial z₀ ![1, 1] := rfl
    rw [hfun]
    exact V.add_mem (V.sub_mem (V.sub_mem (RadialBasis.const_mem_euclideanPolySubspace 2 2 1)
      (V.smul_mem 4 (hsm ![2, 0] (by decide))))
      (V.smul_mem 4 (hsm ![0, 2] (by decide))))
      (V.smul_mem 4 (hsm ![1, 1] (by decide)))
  have hp_van : ∀ j : Fin 6, j ≠ 0 → p (sixPointInOmega1 j) = 0 := fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · simp [p, z₀, sixPointInOmega1, Fin.prod_univ_two]; norm_num
    · simp [p, z₀, sixPointInOmega1, Fin.prod_univ_two]; norm_num
    · simp [p, z₀, sixPointInOmega1, Fin.prod_univ_two]; norm_num
    · simp [p, z₀, sixPointInOmega1, Fin.prod_univ_two]; norm_num
    · simp [p, z₀, sixPointInOmega1, Fin.prod_univ_two]; norm_num
  have hp_zero : p (sixPointInOmega1 0) = 1 := by
    simp [p, z₀, sixPointInOmega1, Fin.prod_univ_two]
  have hp_cd : ContDiffAt ℝ 2 p z₀ :=
    (RadialBasis.contDiff_of_mem_euclideanPolySubspace hp_mem 2).contDiffAt
  have hp_lap : Laplacian.laplacian p z₀ = -16 := by
    rw [← sum_partialDeriv_two_eq_laplacian hp_cd]
    have hsm_cd : ∀ α : Fin 2 → ℕ, ∀ γ : Fin 2 → ℕ,
        ContDiffAt ℝ (multiIndexOrder α) (shiftedMonomial z₀ γ) z₀ := fun α γ ↦ by
      have hfn : shiftedMonomial z₀ γ =
          fun z ↦ RadialBasis.euclideanMonomial 2 γ (z - z₀) := funext fun z ↦ by
        rw [shiftedMonomial_apply, RadialBasis.euclideanMonomial_def]
        rfl
      rw [hfn]
      exact ((RadialBasis.contDiff_euclideanMonomial 2 γ _).comp
        (contDiff_id.sub contDiff_const)).contDiffAt
    have hcalc : ∀ α : Fin 2 → ℕ,
        partialDeriv α p z₀ =
          partialDeriv α (fun _ ↦ (1 : ℝ)) z₀ -
            4 * partialDeriv α (shiftedMonomial z₀ ![2, 0]) z₀ -
            4 * partialDeriv α (shiftedMonomial z₀ ![0, 2]) z₀ +
            4 * partialDeriv α (shiftedMonomial z₀ ![1, 1]) z₀ := fun α ↦ by
      have hconst_cd : ContDiffAt ℝ (multiIndexOrder α)
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) z₀ := contDiffAt_const
      have h1_cd : ContDiffAt ℝ (multiIndexOrder α)
          (fun z ↦ (1 : ℝ) + (-4) * shiftedMonomial z₀ ![2, 0] z) z₀ :=
        hconst_cd.add (contDiffAt_const.mul (hsm_cd α ![2, 0]))
      have h2_cd : ContDiffAt ℝ (multiIndexOrder α)
          (fun z ↦ ((1 : ℝ) + (-4) * shiftedMonomial z₀ ![2, 0] z) +
            (-4) * shiftedMonomial z₀ ![0, 2] z) z₀ :=
        h1_cd.add (contDiffAt_const.mul (hsm_cd α ![0, 2]))
      have hp' : p = fun z ↦
          (((1 : ℝ) + (-4) * shiftedMonomial z₀ ![2, 0] z) +
            (-4) * shiftedMonomial z₀ ![0, 2] z) +
            4 * shiftedMonomial z₀ ![1, 1] z := by
        ext z; dsimp [p]; ring
      rw [hp', partialDeriv_add α h2_cd (contDiffAt_const.mul (hsm_cd α ![1, 1])),
        partialDeriv_add α h1_cd (contDiffAt_const.mul (hsm_cd α ![0, 2])),
        partialDeriv_add α hconst_cd (contDiffAt_const.mul (hsm_cd α ![2, 0])),
        partialDeriv_smul α (-4) (hsm_cd α ![2, 0]),
        partialDeriv_smul α (-4) (hsm_cd α ![0, 2]),
        partialDeriv_smul α 4 (hsm_cd α ![1, 1])]
      ring
    rw [Fin.sum_univ_two, hcalc (Pi.single 0 2), hcalc (Pi.single 1 2)]
    have hconst0 : ∀ α : Fin 2 → ℕ, α = Pi.single 0 2 ∨ α = Pi.single 1 2 →
        partialDeriv α (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) z₀ = 0 := fun α hα ↦ by
      have h1eq : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) =
          shiftedMonomial z₀ ![0, 0] := funext fun z ↦ by
        simp [Fin.prod_univ_two]
      rw [h1eq, partialDeriv_shiftedMonomial_self]
      split_ifs with heq
      · have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        rcases hα with h | h <;> rw [h] at h0 h1 <;> simp at h0 h1
      · rfl
    rw [hconst0 _ (Or.inl rfl), hconst0 _ (Or.inr rfl),
      partialDeriv_shiftedMonomial_self, partialDeriv_shiftedMonomial_self,
      partialDeriv_shiftedMonomial_self, partialDeriv_shiftedMonomial_self,
      partialDeriv_shiftedMonomial_self, partialDeriv_shiftedMonomial_self]
    have heq0 : (Pi.single (0 : Fin 2) 2 : Fin 2 → ℕ) = ![2, 0] := by
      ext i; fin_cases i <;> simp
    have heq1 : (Pi.single (1 : Fin 2) 2 : Fin 2 → ℕ) = ![0, 2] := by
      ext i; fin_cases i <;> simp
    simp [heq0, heq1, multiIndexFactorial_def, Fin.prod_univ_two]
    norm_num
  have hunit0 : IsUnit (RadialBasis.phsSaddleMatrix 2 3 2 sixPointInOmega1) :=
    (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (by norm_num) (by norm_num)
      injective_sixPointInOmega1).mpr isPolyUnisolventOn_sixPointInOmega1
  have hW00 : RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1 z₀ 0 = -16 := by
    have hsum := RadialBasis.sum_phsLaplacianWeights_mul_eq_laplacian_of_mem_euclideanPolySubspace
      hunit0 z₀ hp_mem
    have hterm : ∀ j : Fin 6,
        RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1 z₀ j * p (sixPointInOmega1 j) =
          if j = 0 then RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1 z₀ 0 else 0 :=
      fun j ↦ by
        by_cases hj : j = 0
        · subst hj; simp [hp_zero]
        · simp [hj, hp_van j hj]
    simp_rw [hterm] at hsum
    simpa [hp_lap] using hsum
  rw [hglob, ← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin
    (RadialBasis.rbfFdGlobalMatrix (fun k : Fin 6 ↦ k = 0)
      (fun k i ↦ RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1
        (sixPointInOmega1 k) i)))).mp ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv0 : RadialBasis.rbfFdGlobalMatrix (fun k : Fin 6 ↦ k = 0)
      (fun k i ↦ RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1
        (sixPointInOmega1 k) i) *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  have hv_ne0 : ∀ k : Fin 6, k ≠ 0 → v k = 0 := fun k hk ↦ by
    have hk_eq := congrFun hv0 k
    simpa [RadialBasis.rbfFdGlobalMatrix_mulVec_apply, hk] using hk_eq
  have hv_zero : v 0 = 0 := by
    have h0_eq := congrFun hv0 0
    simp only [RadialBasis.rbfFdGlobalMatrix_mulVec_apply, ↓reduceIte, Pi.zero_apply] at h0_eq
    have hsum0 : (∑ j : Fin 6,
        RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1 (sixPointInOmega1 0) j * v j) =
        RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1 (sixPointInOmega1 0) 0 * v 0 := by
      refine Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hv_ne0 j hj]) (by simp)
    rw [hsum0] at h0_eq
    change RadialBasis.phsLaplacianWeights 2 3 2 sixPointInOmega1 z₀ 0 * v 0 = 0 at h0_eq
    rw [hW00] at h0_eq
    exact (mul_eq_zero.mp h0_eq).resolve_left (by norm_num)
  ext k
  by_cases hk : k = 0
  · subst hk; exact hv_zero
  · exact hv_ne0 k hk

/-- Non-vacuity witness for `delaunayBoundaryEdgeCond` on $\Omega_1$ with the Section 8
edge-length threshold $\zeta = \mathrm{expZeta} = 1/4$ (`main.tex:658–660, 715`). -/
theorem delaunayBoundaryEdgeCond_omega1_witness :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    delaunayBoundaryEdgeCond omega1 {x₁, x₂, x₃} expZeta x₁ x₂ x₃ := by
  intro x₁ x₂ x₃
  have hx₁_fr : x₁ ∈ frontier omega1 := by
    rw [mem_frontier_omega1_iff, mem_omega1_iff]
    simp [x₁]
  have hx₂_fr : x₂ ∈ frontier omega1 := by
    rw [mem_frontier_omega1_iff, mem_omega1_iff]
    simp [x₂]
  have hne₁₂ : x₁ ≠ x₂ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x₁, x₂] at h0
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hp₁ : dist p x₁ = 1 / 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [p, x₁, Fin.sum_univ_two]
  have hp₂ : dist p x₂ = 1 / 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, p, x₂, Real.norm_eq_abs, sq_abs]
    rw [show (1 / 2 - 1 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hp₃ : 1 / 2 < dist p x₃ := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, p, x₃, Real.norm_eq_abs, sq_abs]
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num
  have hedge : IsDelaunayEdge ({x₁, x₂, x₃} : Finset (EuclideanSpace ℝ (Fin 2))) x₁ x₂ := by
    rw [isDelaunayEdge_iff]
    refine ⟨by simp, by simp, hne₁₂, p, 1 / 2, by norm_num, hp₁, hp₂, fun w hw hw₁ hw₂ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact absurd rfl hw₁
    · exact absurd rfl hw₂
    · exact hp₃
  have htri : IsDelaunayTriangle {x₁, x₂, x₃} x₁ x₂ x₃ := isDelaunayTriangle_witness
  have hd₁₂ : dist x₁ x₂ = 1 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [x₁, x₂, Fin.sum_univ_two]
  have hd₁₃ : dist x₁ x₃ = 1 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [x₁, x₃, Fin.sum_univ_two]
  have hd₂₃ : dist x₂ x₃ = Real.sqrt 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, x₂, x₃, Real.norm_eq_abs, sq_abs]
    norm_num
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [delaunayBoundaryEdgeCond_iff]
  refine ⟨hx₁_fr, hx₂_fr, hedge, htri, ?_⟩
  rw [hd₁₂, hd₁₃, hd₂₃, expZeta_def]
  linarith

end NonVacuity2D

end Papers.arxiv_2607_14057
