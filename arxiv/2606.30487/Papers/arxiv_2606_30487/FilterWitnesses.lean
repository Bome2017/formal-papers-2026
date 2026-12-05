module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30487.AnalyticalExamples
public import Papers.arxiv_2606_30487.ApproximationErrorBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.Normed

/-!
# Joint Intended-Domain Non-Vacuity Witnesses for Section III Main Theorems

Constructive `n = 2` nonlinear joint-satisfiability witnesses demonstrating that the full
hypothesis bundles of Theorem 2, Theorem 3, and
Theorem 6 are simultaneously inhabited on genuine nonlinear
dynamical systems:

* `witness_theorem1_nonlinear_fin2`: 2D nonlinear Example 1 system (`ex1Drift (-0.1) (-0.3) 1`,
  `ex1Phi (-3.1)`, `ex1R`, `ex1Q`) invoking `theorem1_exists_exact_HJSol`.
* `witness_theorem2_value_error_bound_fin2`: 2D `arctan` nonlinear system with non-spanned output
  `h(x) = (|arctan x₁|)` (`delta_h = π > 0`, `delta = π / 2 > 0`) invoking
  `theorem2_value_error_bound`.
* `witness_theorem2_estimate_error_bound_fin2`: 2D nonlinear bi-Lipschitz `tanh`-shear system with
  explicit global strong convexity modulus `gamma = 9 / 10 > 0`, `delta_h = 1 > 0`,
  `IsKoopmanComparableOn Φ` in both directions, and `V ≠ V_Φ` invoking
  `theorem2_estimate_error_bound`.
* `witness_theorem3_lifted_sandwich_fin2`: 2D `arctan` system lifted to 3D via `q₁(z) = (z₁²)`
  with global `L = π` (`theorem3_lifted_sandwich_sharp`), plus equidimensional lifting on Example 1
  (`theorem3_lifted_bounds_eqdim`).

## Source correspondence

Validates joint satisfiability of Theorem 2, Theorem 3,
and Theorem 6 from
`NonlinearEstimation.tex` (`arXiv:2606.30487v1`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2606_30487

section FilterWitnessHelpers

private noncomputable def fCoordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

private lemma fCoordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fCoordCLM n i x = x.ofLp i := rfl

private lemma fHasFDerivAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) (fCoordCLM n i) x :=
  (fCoordCLM n i).hasFDerivAt

private lemma fHasFDerivAt_toLp {n m : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (L : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, HasFDerivAt (g i) (L i) x) :
    HasFDerivAt (fun y ↦ WithLp.toLp 2 (fun i ↦ g i y))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi L)) x :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
    x (hasFDerivAt_pi.mpr hg)

private lemma fPosDef_one (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isSymm_one, fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.one_mulVec, dotProduct]
  have hne : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h0; push Not at h0; exact hx (funext h0)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

private lemma fNorm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two]
  ring

private lemma fNorm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_one]
  ring

private lemma fNorm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  ring

private lemma fHasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
  rw [show Real.tanh = fun u ↦ Real.sinh u / Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne').congr_deriv
    ?_
  have hsq : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  field_simp [(Real.cosh_pos t).ne']; linarith

private lemma fAbs_tanh_sub_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hbound : ∀ t : ℝ, ‖(Real.cosh t)⁻¹ ^ 2‖ ≤ (1 : ℝ) := fun t ↦ by
    have hc : 1 ≤ Real.cosh t := Real.one_le_cosh t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), inv_pow, inv_le_one_iff₀]
    exact Or.inr (by nlinarith)
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (fHasDerivAt_tanh t).hasDerivWithinAt) (fun t _ ↦ hbound t) (mem_univ b)
    (mem_univ a)
  simpa [Real.norm_eq_abs] using h

private lemma fAsympDom_zero_gap {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T : ℝ} (hbd : ∀ x, ∀ t ∈ Icc 0 T, u x t ≤ v x t) :
    IsAsymptoticallyDominatedOn u v T := fun η hη ↦
  ⟨1, one_pos, fun x _ t ht ↦ by linarith [hbd x t ht]⟩

private lemma fAsympDom_decay_inv_sq {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {T c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    (hbd : ∀ x, ∀ t ∈ Icc 0 T, u x t - v x t ≤ c / (1 + d * ‖x‖ ^ 2)) :
    IsAsymptoticallyDominatedOn u v T := fun η hη ↦ by
  refine ⟨1 + Real.sqrt (c / (d * η)), by positivity, fun x hx t ht ↦ ?_⟩
  have hsqrt : Real.sqrt (c / (d * η)) ≤ ‖x‖ := by linarith [Real.sqrt_nonneg (c / (d * η))]
  have hsq : c / (d * η) ≤ ‖x‖ ^ 2 := by
    calc c / (d * η)
        = (Real.sqrt (c / (d * η))) ^ 2 := (Real.sq_sqrt (div_nonneg hc (mul_pos hd hη).le)).symm
      _ ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (c / (d * η))]) hsqrt
  have hden : 0 < 1 + d * ‖x‖ ^ 2 := by positivity
  have hmul : c ≤ η * (1 + d * ‖x‖ ^ 2) := by
    have h1 : c ≤ ‖x‖ ^ 2 * (d * η) := (div_le_iff₀ (mul_pos hd hη)).mp hsq
    nlinarith
  exact (hbd x t ht).trans ((div_le_iff₀ hden).mpr hmul)

private lemma fArctanPair_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![Real.arctan (y.ofLp 0), Real.arctan (y.ofLp 1)])
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(1 / (1 + x.ofLp 0 ^ 2)) • fCoordCLM 2 0,
            (1 / (1 + x.ofLp 1 ^ 2)) • fCoordCLM 2 1])) x := by
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (y.ofLp 0))
      ((1 / (1 + x.ofLp 0 ^ 2)) • fCoordCLM 2 0) x := by
    refine ((Real.hasDerivAt_arctan (x.ofLp 0)).comp_hasFDerivAt x
      (fHasFDerivAt_coord 0 x)).congr_fderiv ?_
    ext v; simp [fCoordCLM_apply, one_div]
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (y.ofLp 1))
      ((1 / (1 + x.ofLp 1 ^ 2)) • fCoordCLM 2 1) x := by
    refine ((Real.hasDerivAt_arctan (x.ofLp 1)).comp_hasFDerivAt x
      (fHasFDerivAt_coord 1 x)).congr_fderiv ?_
    ext v; simp [fCoordCLM_apply, one_div]
  refine fHasFDerivAt_toLp ![(1 / (1 + x.ofLp 0 ^ 2)) • fCoordCLM 2 0,
    (1 / (1 + x.ofLp 1 ^ 2)) • fCoordCLM 2 1] fun i ↦ ?_
  fin_cases i <;> [exact hd0; exact hd1]

private lemma fArctanPair_jacobian_unit (x : EuclideanSpace ℝ (Fin 2)) :
    IsUnit (jacobianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![Real.arctan (y.ofLp 0), Real.arctan (y.ofLp 1)]) x) := by
  have hJ : jacobianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![Real.arctan (y.ofLp 0), Real.arctan (y.ofLp 1)]) x =
      !![1 / (1 + x.ofLp 0 ^ 2), 0; 0, 1 / (1 + x.ofLp 1 ^ 2)] := by
    ext i j; rw [jacobianMatrix_apply, (fArctanPair_fderiv x).fderiv]
    fin_cases i <;> fin_cases j <;> simp [fCoordCLM_apply, EuclideanSpace.single]
  rw [Matrix.isUnit_iff_isUnit_det, hJ, Matrix.det_fin_two]
  have hp0 : 0 < 1 + x.ofLp 0 ^ 2 := by positivity
  have hp1 : 0 < 1 + x.ofLp 1 ^ 2 := by positivity
  exact isUnit_iff_ne_zero.mpr (by simp [hp0.ne', hp1.ne'])

end FilterWitnessHelpers

/-! ### Theorem 2 Non-Vacuity Witness (`n = 2`, Nonlinear Example 1) -/

/-- Joint intended-domain non-vacuity witness for `theorem1_exists_exact_HJSol` on the 2D
nonlinear system `ex1Drift (-0.1) (-0.3) 1`, with genuine quadratic nonlinearity in `f` and `Φ`. -/
theorem witness_theorem1_nonlinear_fin2 :
    let f := ex1Drift (-0.1) (-0.3) 1
    let Φ := ex1Phi (-3.1)
    let Lam := ex1Lambda (-0.1) (-0.3)
    let R := ex1R
    let Q := ex1Q
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ matCLM C (Φ x)
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    (∃ a b, f (a + b) ≠ f a + f b) ∧
      ∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ → EuclideanSpace ℝ (Fin 2)) (r : ℝ → ℝ),
        IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (P t).PosDef) ∧
        (∀ x, quadValueFunction Φ P s r x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x)) ∧
        IsClassicalHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1
          (quadValueFunction Φ P s r) ∧
        IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1
          (quadValueFunction Φ P s r) := by
  intro f Φ Lam R Q C h y S₀ μ
  have heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ := by
    have h4 := erratum_example1_eigenfunction_sign.2.2.2
    rwa [erratum_example1_eigenfunction_sign.2.1] at h4
  have hnonlin : ∃ a b, f (a + b) ≠ f a + f b := by
    refine ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0], fun h0 ↦ ?_⟩
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    simp [f] at hc
    norm_num at hc
  obtain ⟨P, s, r, hsys, hP_pd, hinit, hcl, hvisc, _⟩ :=
    theorem1_exists_exact_HJSol (T := 1) (by norm_num) ex1R_posDef ex1Q_posDef continuousOn_const
      (fPosDef_one 2) μ (fun _ _ ↦ rfl) heig
      (continuous_iff_continuousAt.mpr fun x ↦ (heig x (mem_univ x)).1.continuousAt)
      (ex1_invertible_jacobian (-3.1))
  exact ⟨hnonlin, P, s, r, hsys, hP_pd, hinit, hcl, hvisc⟩

/-! ### Theorem 3 Non-Vacuity Witnesses (`n = 2`, Value & Estimate Bounds) -/

/-- Joint intended-domain non-vacuity witness for `theorem2_value_error_bound` on the 2D
nonlinear `arctan` system with non-spanned output `h(x) = (|arctan x₁|)` (`delta_h = π > 0`,
`delta = π / 2 > 0`). -/
theorem witness_theorem2_value_error_bound_fin2 :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![Real.arctan (x.ofLp 0), Real.arctan (x.ofLp 1)]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2
      ![-(1 + x.ofLp 0 ^ 2) * Real.arctan (x.ofLp 0),
        -(1 + x.ofLp 1 ^ 2) * Real.arctan (x.ofLp 1)]
    let Lam : Matrix (Fin 2) (Fin 2) ℝ := -1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![|Real.arctan (x.ofLp 0)|]
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    (∀ C', ¬ IsInEigenfunctionSpanOn Φ h Set.univ C') ∧
      0 < Real.pi ∧
      ∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ → EuclideanSpace ℝ (Fin 2)) (r : ℝ → ℝ)
        (V : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
        IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 1) ∧
        IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1 V ∧
        (∀ x, V x 0 = quadValueFunction Φ P s r x 0) ∧
        (∀ x, ‖h x - matCLM C (Φ x)‖ ≤ Real.pi) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖y t - h x‖ ≤ Real.pi / 2) ∧
        (∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
          |V x t - quadValueFunction Φ P s r x t| ≤
            valueErrorBound Q Real.pi (fun _ ↦ Real.pi / 2) t) := by
  intro Φ f Lam R Q C h y
  have hnonspan : ∀ C', ¬ IsInEigenfunctionSpanOn Φ h Set.univ C' := by
    intro C' hsp
    have hp := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (hsp (WithLp.toLp 2 ![1, 0]) (mem_univ _))
    have hm := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (hsp (WithLp.toLp 2 ![-1, 0]) (mem_univ _))
    simp only [h, Φ, matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.arctan_one, Real.arctan_neg,
      Real.arctan_zero, mul_zero, add_zero, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)] at hp hm
    have hpi : Real.pi / 2 = 0 := by linarith
    linarith [Real.pi_pos]
  have heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ := fun x _ ↦ by
    refine ⟨(fArctanPair_fderiv x).differentiableAt, ?_⟩
    rw [(fArctanPair_fderiv x).fderiv]
    ext i; fin_cases i
    · change (1 / (1 + x.ofLp 0 ^ 2)) * (-(1 + x.ofLp 0 ^ 2) * Real.arctan (x.ofLp 0)) =
        ((matCLM (-1 : Matrix (Fin 2) (Fin 2) ℝ)) (Φ x)).ofLp 0
      rw [matCLM_neg, matCLM_one, neg_apply, ContinuousLinearMap.id_apply, PiLp.neg_apply]
      have hp : 1 + x.ofLp 0 ^ 2 ≠ 0 := by positivity
      change _ = -Real.arctan (x.ofLp 0); field_simp
    · change (1 / (1 + x.ofLp 1 ^ 2)) * (-(1 + x.ofLp 1 ^ 2) * Real.arctan (x.ofLp 1)) =
        ((matCLM (-1 : Matrix (Fin 2) (Fin 2) ℝ)) (Φ x)).ofLp 1
      rw [matCLM_neg, matCLM_one, neg_apply, ContinuousLinearMap.id_apply, PiLp.neg_apply]
      have hp : 1 + x.ofLp 1 ^ 2 ≠ 0 := by positivity
      change _ = -Real.arctan (x.ofLp 1); field_simp
  obtain ⟨P, s, r, _, _, _, hsys, _, hP_symm, _⟩ := existsUnique_kbkRiccatiSystem_Icc (T := 1)
    (by norm_num) Lam (fPosDef_one 2).posSemidef (fPosDef_one 1) C continuousOn_const
    (fPosDef_one 2) 0
  have hH_eq : hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y =
      hjHamiltonian f (fun z ↦ matCLM C (Φ z)) (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y := by
    ext x p t
    have hq : ⟪y t - h x, matCLM Q⁻¹ (y t - h x)⟫_ℝ =
        ⟪y t - matCLM C (Φ x), matCLM Q⁻¹ (y t - matCLM C (Φ x))⟫_ℝ := by
      simp only [y, Q, inv_one, matCLM_one, ContinuousLinearMap.id_apply, zero_sub,
        inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, fNorm_sq_fin1]
      simp [h, C, Φ, matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sq_abs]
    simp only [hjHamiltonian_def, hq]
  have hV_cl := quadValueFunction_isClassicalHJSol (fun _ _ ↦ rfl) heig
    (continuous_iff_continuousAt.mpr fun x ↦ (heig x (mem_univ x)).1.continuousAt)
    fArctanPair_jacobian_unit Matrix.isSymm_one isUnit_one Matrix.isSymm_one isUnit_one hP_symm hsys
  rw [← hH_eq] at hV_cl
  have hV_visc : IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1
      (quadValueFunction Φ P s r) :=
    ⟨hV_cl.subsol.isViscosityHJSubsol, hV_cl.supersol.isViscosityHJSupersol⟩
  have hproj : ∀ x, ‖h x - matCLM C (Φ x)‖ ≤ Real.pi := fun x ↦ by
    have hsq : ‖h x - matCLM C (Φ x)‖ ^ 2 ≤ Real.pi ^ 2 := by
      rw [fNorm_sq_fin1]
      have heq :
          (h x - matCLM C (Φ x)).ofLp 0 = |Real.arctan (x.ofLp 0)| - Real.arctan (x.ofLp 0) :=
        by simp [h, C, Φ, matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      have harc : |Real.arctan (x.ofLp 0)| ≤ Real.pi / 2 :=
        (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
      have hsub : |(|Real.arctan (x.ofLp 0)| - Real.arctan (x.ofLp 0))| ≤ Real.pi := by
        have ha := abs_le.mp harc
        rw [abs_le]
        rcases le_total 0 (Real.arctan (x.ofLp 0)) with h0 | h0
        · rw [abs_of_nonneg h0, sub_self]; constructor <;> linarith [Real.pi_pos]
        · rw [abs_of_nonpos h0]; constructor <;> linarith
      have hle := abs_le.mp hsub
      exact sq_le_sq' hle.1 hle.2
    exact le_of_pow_le_pow_left₀ two_ne_zero Real.pi_pos.le hsq
  have hobs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖y t - h x‖ ≤ Real.pi / 2 := fun t _ x ↦ by
    have hsq : ‖y t - h x‖ ^ 2 ≤ (Real.pi / 2) ^ 2 := by
      rw [fNorm_sq_fin1]
      have heq : (y t - h x).ofLp 0 = -|Real.arctan (x.ofLp 0)| := by simp [y, h]
      rw [heq, neg_sq, sq_abs]
      have harc : |Real.arctan (x.ofLp 0)| ≤ Real.pi / 2 :=
        (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
      have hle := abs_le.mp harc
      exact sq_le_sq' hle.1 hle.2
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  refine ⟨hnonspan, Real.pi_pos, P, s, r, quadValueFunction Φ P s r, hsys, hV_visc, fun _ ↦ rfl,
    hproj, hobs, ?_⟩
  exact theorem2_value_error_bound (T := 1) (by norm_num) (fPosDef_one 2)
    (fPosDef_one 1) heig
    (continuous_iff_continuousAt.mpr fun x ↦ (heig x (mem_univ x)).1.continuousAt)
    fArctanPair_jacobian_unit hP_symm hsys Real.pi_pos.le continuousOn_const
    (fun _ _ ↦ by positivity) hproj hobs hV_visc (fun _ ↦ rfl)
    (Or.inl (fAsympDom_zero_gap fun _ _ _ ↦ le_rfl))
    (Or.inl (fAsympDom_zero_gap fun _ _ _ ↦ le_rfl))

/-- Joint intended-domain non-vacuity witness for `theorem2_estimate_error_bound` on the 2D
nonlinear bi-Lipschitz `tanh`-shear system with global strong convexity (`gamma = 9 / 10 > 0`),
nonzero `delta_h = 1`, true uniform asymptotic domination (`V(x, t) - V_Φ(x, t) → 0` as
`‖x‖ → ∞`), and distinct true/projected value functions (`V ≠ VΦ`). -/
theorem witness_theorem2_estimate_error_bound_fin2 :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1 + (1 / 4 : ℝ) * Real.tanh (x.ofLp 0)]
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2
      ![-x.ofLp 0,
        -(x.ofLp 1 + (1 / 4 : ℝ) * Real.tanh (x.ofLp 0)) +
          (1 / 4 : ℝ) * x.ofLp 0 * (Real.cosh (x.ofLp 0))⁻¹ ^ 2]
    let Lam : Matrix (Fin 2) (Fin 2) ℝ := -1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
    let C : Matrix (Fin 3) (Fin 2) ℝ := 0
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 10 : ℝ) / (1 + ‖z‖ ^ 2)
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (-(1 / 5 : ℝ) / (1 + ‖z‖ ^ 2) ^ 2) • z
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun x ↦
      let z := Φ x
      let h₀ := ⟪g z, z⟫_ℝ
      let h₁ := ‖g z‖ ^ 2
      WithLp.toLp 2 ![h₀, h₁, Real.sqrt (2 * φ z - h₀ ^ 2 - h₁ ^ 2)]
    let y : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ WithLp.toLp 2 ![-t, -(1 / 2 : ℝ) * t ^ 2, 0]
    (∃ a b, Φ (a + b) ≠ Φ a + Φ b) ∧
      ∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ → EuclideanSpace ℝ (Fin 2)) (r : ℝ → ℝ)
        (V : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (gamma : ℝ),
        0 < gamma ∧
        IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 1) ∧
        IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1 V ∧
        (∀ x, V x 0 = quadValueFunction Φ P s r x 0) ∧
        (∃ x t, V x t ≠ quadValueFunction Φ P s r x t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ≤
          2 * Real.sqrt (valueErrorBound Q 1 (fun _ ↦ 3) t / min gamma gamma)) := by
  intro Φ f Lam R Q C φ g h y
  have hnonlin : ∃ a b, Φ (a + b) ≠ Φ a + Φ b := by
    refine ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0], fun h0 ↦ ?_⟩
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    simp only [Φ, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_add_one_eq_two,
      zero_add] at hc
    have h2 : Real.tanh 2 ≠ 2 * Real.tanh 1 := by
      have hmono : Real.tanh 2 = 2 * Real.tanh 1 / (1 + Real.tanh 1 ^ 2) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
          show (2 : ℝ) = 2 * 1 by ring, Real.sinh_two_mul, Real.cosh_two_mul]
        have hc1 : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
        have hch : Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2 ≠ 0 := by positivity
        field_simp
      have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
      have ht1 : 0 < Real.tanh 1 := by
        rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hs1 (Real.cosh_pos 1)
      have ht_pos : 0 < Real.tanh 1 ^ 2 := sq_pos_of_pos ht1
      intro heq; rw [hmono] at heq
      have : 2 * Real.tanh 1 / (1 + Real.tanh 1 ^ 2) < 2 * Real.tanh 1 :=
        div_lt_self (by positivity) (by linarith)
      linarith
    exact h2 (by linarith)
  have hPhi_fd : ∀ x, HasFDerivAt Φ
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![fCoordCLM 2 0,
          fCoordCLM 2 1 + ((1 / 4 : ℝ) * (Real.cosh (x.ofLp 0))⁻¹ ^ 2) • fCoordCLM 2 0])) x :=
    fun x ↦ by
      have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) (fCoordCLM 2 0) x :=
        fHasFDerivAt_coord 0 x
      have hd1_th : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * Real.tanh (y.ofLp 0))
          (((1 / 4 : ℝ) * (Real.cosh (x.ofLp 0))⁻¹ ^ 2) • fCoordCLM 2 0) x := by
        refine (((fHasDerivAt_tanh (x.ofLp 0)).comp_hasFDerivAt x
          (fHasFDerivAt_coord 0 x)).const_mul (1 / 4 : ℝ)).congr_fderiv ?_
        ext v; simp [fCoordCLM_apply]; ring
      have hd1 := (fHasFDerivAt_coord 1 x).add hd1_th
      refine fHasFDerivAt_toLp ![fCoordCLM 2 0,
        fCoordCLM 2 1 + ((1 / 4 : ℝ) * (Real.cosh (x.ofLp 0))⁻¹ ^ 2) • fCoordCLM 2 0] fun i ↦ ?_
      fin_cases i <;> [exact hd0; exact hd1]
  have hPhi_unit : ∀ x, IsUnit (jacobianMatrix Φ x) := fun x ↦ by
    have hJ : jacobianMatrix Φ x = !![1, 0; (1 / 4 : ℝ) * (Real.cosh (x.ofLp 0))⁻¹ ^ 2, 1] := by
      ext i j; rw [jacobianMatrix_apply, (hPhi_fd x).fderiv]
      fin_cases i <;> fin_cases j <;> simp [fCoordCLM_apply, EuclideanSpace.single]
    rw [Matrix.isUnit_iff_isUnit_det, hJ, Matrix.det_fin_two]; norm_num
  have heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ := fun x _ ↦ by
    refine ⟨(hPhi_fd x).differentiableAt, ?_⟩
    rw [(hPhi_fd x).fderiv]
    ext i; fin_cases i
    · change (f x).ofLp 0 = ((matCLM (-1 : Matrix (Fin 2) (Fin 2) ℝ)) (Φ x)).ofLp 0
      rw [matCLM_neg, matCLM_one, neg_apply, ContinuousLinearMap.id_apply, PiLp.neg_apply]
      rfl
    · change (f x).ofLp 1 + (1 / 4 : ℝ) * (Real.cosh (x.ofLp 0))⁻¹ ^ 2 * (f x).ofLp 0 =
        ((matCLM (-1 : Matrix (Fin 2) (Fin 2) ℝ)) (Φ x)).ofLp 1
      rw [matCLM_neg, matCLM_one, neg_apply, ContinuousLinearMap.id_apply, PiLp.neg_apply]
      change -(x.ofLp 1 + (1 / 4 : ℝ) * Real.tanh (x.ofLp 0)) +
          (1 / 4 : ℝ) * x.ofLp 0 * (Real.cosh (x.ofLp 0))⁻¹ ^ 2 +
          (1 / 4 : ℝ) * (Real.cosh (x.ofLp 0))⁻¹ ^ 2 * (-x.ofLp 0) =
        -(x.ofLp 1 + (1 / 4 : ℝ) * Real.tanh (x.ofLp 0))
      ring
  have hPhi0 : Φ 0 = 0 := by ext i; fin_cases i <;> simp [Φ, Real.tanh_eq_sinh_div_cosh]
  have hbilip : ∀ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ ‖Φ x‖ ^ 2 := fun x ↦ by
    rw [fNorm_sq_fin2, fNorm_sq_fin2]
    have h0 : (Φ x).ofLp 0 = x.ofLp 0 := rfl
    have h1 : (Φ x).ofLp 1 = x.ofLp 1 + (1 / 4 : ℝ) * Real.tanh (x.ofLp 0) := rfl
    have htx : |Real.tanh (x.ofLp 0)| ≤ |x.ofLp 0| := by
      simpa [Real.tanh_eq_sinh_div_cosh] using fAbs_tanh_sub_le (x.ofLp 0) 0
    have hδ : ((1 / 4 : ℝ) * Real.tanh (x.ofLp 0)) ^ 2 ≤ (1 / 16 : ℝ) * x.ofLp 0 ^ 2 := by
      nlinarith [sq_abs (Real.tanh (x.ofLp 0)), sq_abs (x.ofLp 0),
        mul_le_mul htx htx (abs_nonneg _) (abs_nonneg _)]
    rw [h0, h1]
    nlinarith [sq_nonneg (x.ofLp 1 + 2 * ((1 / 4 : ℝ) * Real.tanh (x.ofLp 0)))]
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (2 : ℝ) • 1
  let s : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let r : ℝ → ℝ := fun t ↦ (1 / 6 : ℝ) * t ^ 3 + (1 / 40 : ℝ) * t ^ 5
  have hy_coords : ∀ t : ℝ,
      (y t).ofLp 0 = -t ∧ (y t).ofLp 1 = -(1 / 2 : ℝ) * t ^ 2 ∧ (y t).ofLp 2 = 0 :=
    fun _ ↦ ⟨rfl, rfl, rfl⟩
  have hyn_sq : ∀ t : ℝ, ‖y t‖ ^ 2 = t ^ 2 + (1 / 4 : ℝ) * t ^ 4 := fun t ↦ by
    rw [fNorm_sq_fin3, (hy_coords t).1, (hy_coords t).2.1, (hy_coords t).2.2]
    ring
  have hP_symm : ∀ t ∈ Icc (0 : ℝ) 1, (P t).IsSymm := fun _ _ ↦ Matrix.isSymm_one.smul _
  have hsys : IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 1) := by
    refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hRHS : (fun _ : ℝ ↦ Cᵀ * Q⁻¹ * C) t + (fun _ : ℝ ↦ -Lamᵀ) t * P t +
          P t * ((fun _ : ℝ ↦ -Lamᵀ) t)ᵀ - P t * (fun _ : ℝ ↦ R) t * P t = (0 : _) := by
        ext i j; simp [P, Lam, R, C]; ring
      rw [hRHS]; exact hasDerivWithinAt_const t (Icc 0 1) ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    · have hRHS : -(matCLM (Lamᵀ + P t * R) (s t)) - matCLM (Cᵀ * Q⁻¹) (y t) = 0 := by
        simp [s, C]
      rw [hRHS]; exact hasDerivWithinAt_const t (Icc 0 1) (0 : EuclideanSpace ℝ (Fin 2))
    · have hyn : ⟪y t, matCLM Q⁻¹ (y t)⟫_ℝ = t ^ 2 + (1 / 4 : ℝ) * t ^ 4 := by
        rw [show Q⁻¹ = (1 : Matrix (Fin 3) (Fin 3) ℝ) by simp [Q], matCLM_one,
          ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hyn_sq t]
      have hRHS : -(1 / 2 : ℝ) * ⟪s t, matCLM R (s t)⟫_ℝ + (1 / 2 : ℝ) * ⟪y t, matCLM Q⁻¹ (y t)⟫_ℝ =
          (1 / 2 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * t ^ 4 := by
        rw [hyn]; simp [s]
        ring
      rw [hRHS]
      have hd1 := ((hasDerivAt_pow 3 t).hasDerivWithinAt (s := Icc 0 1)).const_mul (1 / 6 : ℝ)
      have hd2 := ((hasDerivAt_pow 5 t).hasDerivWithinAt (s := Icc 0 1)).const_mul (1 / 40 : ℝ)
      refine (hd1.fun_add hd2).congr_deriv ?_
      ring
  let VΦ := quadValueFunction Φ P s r
  let V : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ VΦ x t + t * φ (Φ x)
  have hrad_sq : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2) ((2 : ℝ) • z) z := fun z ↦ by
    have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2) =
        fun w ↦ (1 / 2 : ℝ) * ⟪w, matCLM ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) w⟫_ℝ := by
      ext w
      rw [matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    simpa only [hfun, matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply] using
      hasGradientAt_half_quadratic (Matrix.isSymm_one.smul (2 : ℝ)) z
  have hphi_grad : ∀ z : EuclideanSpace ℝ (Fin 2), HasGradientAt φ (g z) z := fun z ↦ by
    have hden : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
    have h1d : HasDerivAt (fun u : ℝ ↦ (1 / 10 : ℝ) / (1 + u))
        (-(1 / 10 : ℝ) / (1 + ‖z‖ ^ 2) ^ 2) (‖z‖ ^ 2) := by
      refine ((hasDerivAt_const (‖z‖ ^ 2) (1 / 10 : ℝ)).div
        ((hasDerivAt_id (‖z‖ ^ 2)).const_add 1) hden).congr_deriv ?_
      dsimp only [id_eq]; ring
    have hfd0 := h1d.comp_hasFDerivAt z (hrad_sq z).hasFDerivAt
    refine hasGradientAt_iff_hasFDerivAt.mpr (hfd0.congr_fderiv ?_)
    ext v
    dsimp only [g]
    rw [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_smul_left]
    ring
  have hrad_nn : ∀ z : EuclideanSpace ℝ (Fin 2),
      0 ≤ 2 * φ z - ⟪g z, z⟫_ℝ ^ 2 - (‖g z‖ ^ 2) ^ 2 := fun z ↦ by
    set u := ‖z‖ ^ 2
    have hu : 0 ≤ u := sq_nonneg _
    have hd : 1 ≤ 1 + u := by linarith
    have hd_pos : 0 < 1 + u := by positivity
    have h0_eq : ⟪g z, z⟫_ℝ = -(1 / 5 : ℝ) * u / (1 + u) ^ 2 := by
      simp only [g, real_inner_smul_left, real_inner_self_eq_norm_sq, u]; ring
    have h1_eq : ‖g z‖ ^ 2 = (1 / 25 : ℝ) * u / (1 + u) ^ 4 := by
      have hc : (-(1 / 5 : ℝ) / (1 + u) ^ 2) ^ 2 = (1 / 25 : ℝ) / (1 + u) ^ 4 := by
        field_simp; ring
      dsimp only [g]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      change (-(1 / 5 : ℝ) / (1 + u) ^ 2) ^ 2 * u = _
      rw [hc]; ring
    have h0_le : ⟪g z, z⟫_ℝ ^ 2 ≤ (1 / 25 : ℝ) / (1 + u) := by
      rw [h0_eq, div_pow, mul_pow, neg_sq]
      have hnum : (1 / 5 : ℝ) ^ 2 * u ^ 2 ≤ (1 / 25 : ℝ) * (1 + u) ^ 3 := by nlinarith
      exact div_le_div_iff₀ (by positivity) hd_pos |>.mpr (by nlinarith)
    have h1_le : (‖g z‖ ^ 2) ^ 2 ≤ (1 / 625 : ℝ) / (1 + u) := by
      rw [h1_eq, div_pow, mul_pow]
      have hpow : u ^ 2 ≤ (1 + u) ^ 7 := by
        have hu1 : u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
        have h15 : 1 ≤ (1 + u) ^ 5 := one_le_pow₀ hd
        calc u ^ 2 ≤ (1 + u) ^ 2 := hu1
          _ = (1 + u) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (1 + u) ^ 2 * (1 + u) ^ 5 := mul_le_mul_of_nonneg_left h15 (sq_nonneg _)
          _ = (1 + u) ^ 7 := by ring
      have hnum : (1 / 25 : ℝ) ^ 2 * u ^ 2 ≤ (1 / 625 : ℝ) * (1 + u) ^ 7 := by nlinarith
      exact div_le_div_iff₀ (by positivity) hd_pos |>.mpr (by nlinarith)
    have h2phi : 2 * φ z = (1 / 5 : ℝ) / (1 + u) := by simp only [φ, u]; ring
    linarith [show (1 / 25 : ℝ) / (1 + u) + (1 / 625 : ℝ) / (1 + u) ≤ (1 / 5 : ℝ) / (1 + u) by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hd_pos.le]
  have hh_coords : ∀ x,
      (h x).ofLp 0 = ⟪g (Φ x), Φ x⟫_ℝ ∧
      (h x).ofLp 1 = ‖g (Φ x)‖ ^ 2 ∧
      (h x).ofLp 2 = Real.sqrt (2 * φ (Φ x) - ⟪g (Φ x), Φ x⟫_ℝ ^ 2 - (‖g (Φ x)‖ ^ 2) ^ 2) :=
    fun _ ↦ ⟨rfl, rfl, rfl⟩
  have hnorm_h_sq : ∀ x, ‖h x‖ ^ 2 = 2 * φ (Φ x) := fun x ↦ by
    rw [fNorm_sq_fin3, (hh_coords x).1, (hh_coords x).2.1, (hh_coords x).2.2,
      Real.sq_sqrt (hrad_nn (Φ x))]
    ring
  have hphi_cont : Continuous φ :=
    continuous_const.div (continuous_const.add (continuous_norm.pow 2)) fun z ↦ by positivity
  have hV_cl :
      IsClassicalHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1 V := by
    have hVPhi_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ VΦ q.1 q.2)
        (univ ×ˢ Icc 0 1) := by
      have hP2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ P q.2)
          (univ ×ˢ Icc 0 1) := continuousOn_const
      have hPhi_c : Continuous Φ :=
        continuous_iff_continuousAt.mpr fun x ↦ (hPhi_fd x).continuousAt
      have hPhi1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Φ q.1)
          (univ ×ˢ Icc 0 1) := (hPhi_c.comp continuous_fst).continuousOn
      have hr2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ r q.2)
          (univ ×ˢ Icc 0 1) :=
        ((continuous_const.mul (continuous_pow 3)).add
          (continuous_const.mul (continuous_pow 5))).comp continuous_snd |>.continuousOn
      have hq1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          (1 / 2 : ℝ) * ⟪Φ q.1, matCLM (P q.2) (Φ q.1)⟫_ℝ) (univ ×ˢ Icc 0 1) :=
        (continuousOn_const (c := (1 / 2 : ℝ))).fun_mul
          (hPhi1.inner ((continuous_matCLM.comp_continuousOn hP2).clm_apply hPhi1))
      have hq2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ⟪s q.2, Φ q.1⟫_ℝ)
          (univ ×ˢ Icc 0 1) :=
        (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin 2)))).inner hPhi1
      exact (hq1.fun_add hq2).fun_add hr2
    have hV_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ V q.1 q.2)
        (univ ×ˢ Icc 0 1) := by
      have hPhi_c : Continuous Φ :=
        continuous_iff_continuousAt.mpr fun x ↦ (hPhi_fd x).continuousAt
      exact hVPhi_cont.fun_add (continuous_snd.continuousOn.fun_mul
        ((hphi_cont.comp (hPhi_c.comp continuous_fst)).continuousOn))
    refine ⟨hV_cont, fun x t ht ↦ ?_⟩
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    let w : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • Φ x + t • g (Φ x)
    let gx : EuclideanSpace ℝ (Fin 2) := matCLM (jacobianMatrix Φ x)ᵀ w
    let vt : ℝ := (1 / 2 : ℝ) * ‖y t‖ ^ 2 + φ (Φ x)
    have hr_dt : HasDerivWithinAt r ((1 / 2 : ℝ) * ‖y t‖ ^ 2) (Icc 0 1) t := by
      rw [hyn_sq t]
      have hd1 := ((hasDerivAt_pow 3 t).hasDerivWithinAt (s := Icc 0 1)).const_mul (1 / 6 : ℝ)
      have hd2 := ((hasDerivAt_pow 5 t).hasDerivWithinAt (s := Icc 0 1)).const_mul (1 / 40 : ℝ)
      exact (hd1.fun_add hd2).congr_deriv (by ring)
    have hV_dt : HasDerivWithinAt (V x) vt (Icc 0 1) t := by
      have hc : HasDerivWithinAt (fun τ ↦ VΦ x τ) ((1 / 2 : ℝ) * ‖y t‖ ^ 2) (Icc 0 1) t := by
        simpa only [VΦ, quadValueFunction_def, zero_add] using
          (hasDerivWithinAt_const t (Icc 0 1)
            ((1 / 2 : ℝ) * ⟪Φ x, matCLM (P t) (Φ x)⟫_ℝ + ⟪s t, Φ x⟫_ℝ)).fun_add hr_dt
      have hlin := ((hasDerivWithinAt_id t (Icc 0 1)).mul_const (φ (Φ x))).congr_deriv (one_mul _)
      exact hc.fun_add hlin
    have hV_dx : HasGradientAt (fun z ↦ V z t) gx x := by
      have h1 : HasGradientAt (fun z ↦ VΦ z t)
          (matCLM (jacobianMatrix Φ x)ᵀ ((2 : ℝ) • Φ x)) x := by
        simpa only [VΦ, P, s, matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply,
          add_zero] using
          hasGradientAt_quadValueFunction (s := s) r (hP_symm t ht_Icc)
            (hPhi_fd x).differentiableAt
      have h2 : HasGradientAt (fun z ↦ φ (Φ z))
          (matCLM (jacobianMatrix Φ x)ᵀ (g (Φ x))) x := by
        have hc := hasGradientAt_comp_fderiv (hphi_grad (Φ x))
          (hPhi_fd x).differentiableAt.hasFDerivAt
        simpa only [← matCLM_jacobianMatrix Φ x, matCLM_adjoint] using hc
      have hfd : HasFDerivAt (fun z ↦ V z t)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gx) x := by
        have hsum := h1.hasFDerivAt.fun_add (h2.hasFDerivAt.const_smul t)
        refine hsum.congr_fderiv ?_
        simp only [gx, w, map_add, map_smul]
      exact hasGradientAt_iff_hasFDerivAt.mpr hfd
    refine ⟨vt, gx, hV_dt, hV_dx, ?_⟩
    have hdrift : ⟪gx, f x⟫_ℝ = ⟪w, -Φ x⟫_ℝ := by
      dsimp only [gx]
      rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, matCLM_jacobianMatrix]
      have he := (heig x (mem_univ x)).2
      simp only [Lam, matCLM_neg, matCLM_one, neg_apply, ContinuousLinearMap.id_apply] at he
      rw [he]
    have hquad_term : ⟪gx, matCLM (koopmanMetricR1 R Φ x)⁻¹ gx⟫_ℝ = ‖w‖ ^ 2 := by
      have hM : jacobianMatrix Φ x * (koopmanMetricR1 R Φ x)⁻¹ * (jacobianMatrix Φ x)ᵀ = R :=
        jacobian_mul_koopmanMetricR1_inv_mul_transpose isUnit_one (hPhi_unit x)
      calc ⟪gx, matCLM (koopmanMetricR1 R Φ x)⁻¹ gx⟫_ℝ
          = ⟪w, matCLM (jacobianMatrix Φ x)
              (matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix Φ x)ᵀ w))⟫_ℝ := by
              dsimp only [gx]
              rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint]
        _ = ⟪w, matCLM (jacobianMatrix Φ x * (koopmanMetricR1 R Φ x)⁻¹ *
              (jacobianMatrix Φ x)ᵀ) w⟫_ℝ := by
              simp only [matCLM_mul, ContinuousLinearMap.comp_apply]
        _ = ‖w‖ ^ 2 := by
              rw [hM]; simp [R]
    have hdrift_exp : ⟪w, -Φ x⟫_ℝ = -2 * ‖Φ x‖ ^ 2 - t * ⟪g (Φ x), Φ x⟫_ℝ := by
      simp only [w, inner_add_left, real_inner_smul_left, inner_neg_right,
        real_inner_self_eq_norm_sq]
      ring
    have hquad_exp :
        ‖w‖ ^ 2 = 4 * ‖Φ x‖ ^ 2 + 4 * t * ⟪g (Φ x), Φ x⟫_ℝ + t ^ 2 * ‖g (Φ x)‖ ^ 2 := by
      dsimp only [w]
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (Φ x) (g (Φ x))]
      ring
    have hobs_exp : ⟪y t - h x, matCLM Q⁻¹ (y t - h x)⟫_ℝ =
        ‖y t‖ ^ 2 - 2 * ⟪y t, h x⟫_ℝ + ‖h x‖ ^ 2 := by
      rw [show Q⁻¹ = (1 : Matrix (Fin 3) (Fin 3) ℝ) by simp [Q], matCLM_one,
        ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    have hyh : ⟪y t, h x⟫_ℝ = -t * ⟪g (Φ x), Φ x⟫_ℝ - (1 / 2 : ℝ) * t ^ 2 * ‖g (Φ x)‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
        (hy_coords t).1, (hy_coords t).2.1, (hy_coords t).2.2,
        (hh_coords x).1, (hh_coords x).2.1, (hh_coords x).2.2]
      ring
    rw [hjHamiltonian_def, hdrift, hquad_term, hdrift_exp, hquad_exp, hobs_exp, hyh, hnorm_h_sq x]
    dsimp only [vt]
    ring
  have hV_visc :
      IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1 V :=
    ⟨hV_cl.subsol.isViscosityHJSubsol, hV_cl.supersol.isViscosityHJSupersol⟩
  have hPhi_norm_sq : ∀ x, VΦ x 0 = ‖Φ x‖ ^ 2 ∧ (∀ t, VΦ x t - VΦ 0 t = ‖Φ x‖ ^ 2) := fun x ↦ by
    refine ⟨?_, fun t ↦ ?_⟩
    · simp [VΦ, quadValueFunction_def, P, s, r, inner_smul_right]
    · simp [VΦ, quadValueFunction_def, P, s, hPhi0, inner_smul_right]
  have hsc_VPhi : ∀ t ∈ Icc (0 : ℝ) 1, IsStronglyConvexAtMin (fun x ↦ VΦ x t) 0 (9 / 10) :=
    fun t _ ↦ ⟨by norm_num, fun x ↦ by
      have hdiff := (hPhi_norm_sq x).2 t
      have hx2 := hbilip x
      have h0x : ‖(0 : EuclideanSpace ℝ (Fin 2)) - x‖ ^ 2 = ‖x‖ ^ 2 := by rw [zero_sub, norm_neg]
      have hle : (9 / 10 : ℝ) / 2 * ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      dsimp only
      rw [h0x]; linarith⟩
  have hsc_V : ∀ t ∈ Icc (0 : ℝ) 1, IsStronglyConvexAtMin (fun x ↦ V x t) 0 (9 / 10) :=
    fun t ht ↦ ⟨by norm_num, fun x ↦ by
      have hdiff := (hPhi_norm_sq x).2 t
      have hx2 := hbilip x
      have h0x : ‖(0 : EuclideanSpace ℝ (Fin 2)) - x‖ ^ 2 = ‖x‖ ^ 2 := by rw [zero_sub, norm_neg]
      have hphi_sub : φ (Φ x) - φ (Φ 0) ≥ -(1 / 10 : ℝ) * ‖Φ x‖ ^ 2 := by
        rw [hPhi0]
        simp only [φ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          div_one]
        have hpos : 0 < 1 + ‖Φ x‖ ^ 2 := by positivity
        have hmul :
            ((1 / 10 : ℝ) - (1 / 10 : ℝ) * ‖Φ x‖ ^ 2) * (1 + ‖Φ x‖ ^ 2) ≤ 1 / 10 := by
          nlinarith [sq_nonneg (‖Φ x‖ ^ 2)]
        have hle : (1 / 10 : ℝ) - (1 / 10 : ℝ) * ‖Φ x‖ ^ 2 ≤ (1 / 10 : ℝ) / (1 + ‖Φ x‖ ^ 2) :=
          (le_div_iff₀ hpos).mpr hmul
        linarith
      have hVt : V x t - V 0 t = ‖Φ x‖ ^ 2 + t * (φ (Φ x) - φ (Φ 0)) := by
        dsimp only [V]; linarith
      have ht_phi : -(1 / 10 : ℝ) * ‖Φ x‖ ^ 2 ≤ t * (φ (Φ x) - φ (Φ 0)) := by
        have hnonpos : φ (Φ x) - φ (Φ 0) ≤ 0 := by
          rw [hPhi0]
          simp only [φ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero, div_one, sub_nonpos]
          exact div_le_self (by norm_num) (by linarith [sq_nonneg ‖Φ x‖])
        nlinarith [ht.1, ht.2]
      dsimp only
      rw [h0x]; linarith⟩
  have hproj : ∀ x, ‖h x - matCLM C (Φ x)‖ ≤ 1 := fun x ↦ by
    have hsq : ‖h x - matCLM C (Φ x)‖ ^ 2 ≤ 1 ^ 2 := by
      simp only [C, matCLM_zero, zero_apply, sub_zero, hnorm_h_sq x]
      have hphi_le : φ (Φ x) ≤ 1 / 10 := by
        dsimp only [φ]
        exact div_le_self (by norm_num) (by linarith [sq_nonneg ‖Φ x‖])
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq
  have hobs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖y t - h x‖ ≤ 3 := fun t ht x ↦ by
    have hy_bd : ‖y t‖ ≤ 2 := by
      have hsq : ‖y t‖ ^ 2 ≤ 2 ^ 2 := by
        rw [hyn_sq t]
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [ht2, sq_nonneg (t ^ 2)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    have hh_bd : ‖h x‖ ≤ 1 := by simpa [C] using hproj x
    exact (norm_sub_le (y t) (h x)).trans (by linarith)
  have hdom1 : IsAsymptoticallyDominatedOn V VΦ 1 :=
    fAsympDom_decay_inv_sq (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) < 1 / 2)
      fun x t ht ↦ by
        have hpos : 0 < 1 + ‖Φ x‖ ^ 2 := by positivity
        have hden : 1 + (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ 1 + ‖Φ x‖ ^ 2 := by linarith [hbilip x]
        have h1 : t * φ (Φ x) ≤ φ (Φ x) :=
          mul_le_of_le_one_left (by dsimp only [φ]; positivity) ht.2
        have h2 : φ (Φ x) ≤ (1 / 10 : ℝ) / (1 + (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        dsimp only [V]; linarith
  have hdom2 : IsAsymptoticallyDominatedOn VΦ V 1 :=
    fAsympDom_zero_gap fun x t ht ↦ by
      have hphi_nn : 0 ≤ φ (Φ x) := by dsimp only [φ]; positivity
      dsimp only [V]
      linarith [mul_nonneg ht.1 hphi_nn]
  have hbd := theorem2_estimate_error_bound (T := 1) (by norm_num) (fPosDef_one 2)
    (fPosDef_one 3) heig
    (continuous_iff_continuousAt.mpr fun x ↦ (heig x (mem_univ x)).1.continuousAt)
    hPhi_unit hP_symm hsys (by norm_num) continuousOn_const (fun _ _ ↦ by norm_num)
    hproj hobs hV_visc (fun x ↦ by dsimp only [V]; rw [zero_mul, add_zero])
    (Or.inl hdom1) (Or.inl hdom2)
    (fun t ht ↦ isMinOn_univ_iff.mpr fun x ↦ by linarith [(hsc_V t ht).2 x, sq_nonneg ‖0 - x‖])
    (fun t ht ↦ isMinOn_univ_iff.mpr fun x ↦ by linarith [(hsc_VPhi t ht).2 x, sq_nonneg ‖0 - x‖])
    hsc_V hsc_VPhi
  refine ⟨hnonlin, P, s, r, V, 9 / 10, by norm_num, hsys, hV_visc,
    fun x ↦ by dsimp only [V]; rw [zero_mul, add_zero],
    ⟨0, 1, fun heq ↦ by dsimp only [V, VΦ, φ] at heq; rw [hPhi0, norm_zero] at heq; linarith⟩, hbd⟩

/-! ### Theorem 6 Non-Vacuity Witnesses (`n = 2`, Lifted KMD) -/

/-- Joint intended-domain non-vacuity witness for `theorem3_lifted_sandwich_sharp` (`n = 2,
m = 1` lifted `arctan` system with global `L = π`) and `theorem3_lifted_bounds_eqdim` (Example 1).
-/
theorem witness_theorem3_lifted_sandwich_fin2 :
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![Real.arctan (x.ofLp 0), Real.arctan (x.ofLp 1)]
    let q₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := ex1LiftQ1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2
      ![-(1 + x.ofLp 0 ^ 2) * Real.arctan (x.ofLp 0),
        -2 * (1 + x.ofLp 1 ^ 2) * Real.arctan (x.ofLp 1)]
    let LamBar : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -2, -2]
    let CBar : Matrix (Fin 1) (Fin 3) ℝ := !![0, 1, 1]
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![Real.arctan (x.ofLp 1) + Real.arctan (x.ofLp 0) ^ 2]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    (∀ C, ¬ IsInEigenfunctionSpanOn Φ h Set.univ C) ∧
      (∃ PPlus PMinus sPlus sMinus rPlus rMinus,
        IsKBKRiccatiSystemOn LamBar
          ((maxEigenvalue R * (1 + Real.pi ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
          Q CBar y PPlus sPlus rPlus (Icc 0 1) ∧
        IsKBKRiccatiSystemOn LamBar 0 Q CBar y PMinus sMinus rMinus (Icc 0 1) ∧
        IsClassicalHJSubsol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1
          (quadValueFunction (blockLift Φ q₁) PPlus sPlus rPlus) ∧
        IsClassicalHJSupersol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) 1
          (quadValueFunction (blockLift Φ q₁) PMinus sMinus rMinus)) ∧
      (∃ PPlus PMinus sPlus sMinus rPlus rMinus,
        IsClassicalHJSubsol
          (hjHamiltonian (ex1Drift (-0.1) (-0.3) 1)
            (fun x ↦ matCLM !![1, 1] (ex1Phi (-3.1) x))
            (fun x ↦ (koopmanMetricR1 ex1R (ex1Phi (-3.1)) x)⁻¹) ex1Q (fun _ ↦ 0)) 1
          (quadValueFunction (ex1Phi (-3.1)) PPlus sPlus rPlus) ∧
        IsClassicalHJSupersol
          (hjHamiltonian (ex1Drift (-0.1) (-0.3) 1)
            (fun x ↦ matCLM !![1, 1] (ex1Phi (-3.1) x))
            (fun x ↦ (koopmanMetricR1 ex1R (ex1Phi (-3.1)) x)⁻¹) ex1Q (fun _ ↦ 0)) 1
          (quadValueFunction (ex1Phi (-3.1)) PMinus sMinus rMinus)) := by
  intro Φ q₁ f LamBar CBar h R Q y
  have hnonspan : ∀ C : Matrix (Fin 1) (Fin 2) ℝ, ¬ IsInEigenfunctionSpanOn Φ h Set.univ C := by
    intro C hsp
    have hp := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (hsp (WithLp.toLp 2 ![1, 0]) (mem_univ _))
    have hm := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (hsp (WithLp.toLp 2 ![-1, 0]) (mem_univ _))
    simp only [h, Φ, matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.arctan_one, Real.arctan_neg,
      Real.arctan_zero, zero_add, mul_zero, add_zero] at hp hm
    have hsq : (Real.pi / 4) ^ 2 = 0 := by linarith
    have hpi : (Real.pi / 4) ^ 2 > 0 := by positivity
    linarith
  have hq_fd : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt q₁
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![(2 * z.ofLp 0) • fCoordCLM 2 0])) z := fun z ↦ by
    refine fHasFDerivAt_toLp ![(2 * z.ofLp 0) • fCoordCLM 2 0] fun i ↦ ?_
    fin_cases i
    exact ((fHasFDerivAt_coord 0 z).pow 2).congr_fderiv
      (by ext v; simp [fCoordCLM_apply])
  have hq_bound : ∀ x, ‖matCLM (jacobianMatrix q₁ (Φ x))‖ ≤ Real.pi := fun x ↦ by
    have hJq : jacobianMatrix q₁ (Φ x) = !![2 * Real.arctan (x.ofLp 0), 0] := by
      ext i j; rw [jacobianMatrix_apply, (hq_fd (Φ x)).fderiv]
      fin_cases i; fin_cases j <;> simp [fCoordCLM_apply, EuclideanSpace.single, Φ]
    refine ContinuousLinearMap.opNorm_le_bound _ Real.pi_pos.le fun v ↦ ?_
    have hsq : ‖matCLM (jacobianMatrix q₁ (Φ x)) v‖ ^ 2 ≤ (Real.pi * ‖v‖) ^ 2 := by
      rw [hJq, fNorm_sq_fin1]
      have hcoord : (matCLM !![2 * Real.arctan (x.ofLp 0), 0] v).ofLp 0 =
          2 * Real.arctan (x.ofLp 0) * v.ofLp 0 := by
        simp [matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hcoord, mul_pow]
      have harc : |Real.arctan (x.ofLp 0)| ≤ Real.pi / 2 :=
        (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
      have hv0 : |v.ofLp 0| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      calc (2 * Real.arctan (x.ofLp 0)) ^ 2 * v.ofLp 0 ^ 2
          = (2 * |Real.arctan (x.ofLp 0)|) ^ 2 * |v.ofLp 0| ^ 2 := by
              simp only [sq_abs, mul_pow]
        _ ≤ Real.pi ^ 2 * ‖v‖ ^ 2 := by
              gcongr; linarith
        _ = (Real.pi * ‖v‖) ^ 2 := (mul_pow _ _ 2).symm
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hLam : ∀ x, fderiv ℝ (blockLift Φ q₁) x (f x) = matCLM LamBar (blockLift Φ q₁ x) := by
    intro x
    have heq : blockLift Φ q₁ = fun z ↦ WithLp.toLp 2 ![Real.arctan (z.ofLp 0),
        Real.arctan (z.ofLp 1), Real.arctan (z.ofLp 0) ^ 2] := by
      ext z k; fin_cases k
      · change (blockPairCLM (Φ z, q₁ (Φ z))).ofLp (Fin.castAdd 1 0) = _
        rw [blockPairCLM_ofLp_castAdd]; rfl
      · change (blockPairCLM (Φ z, q₁ (Φ z))).ofLp (Fin.castAdd 1 1) = _
        rw [blockPairCLM_ofLp_castAdd]; rfl
      · change (blockPairCLM (Φ z, q₁ (Φ z))).ofLp (Fin.natAdd 2 (0 : Fin 1)) = _
        rw [blockPairCLM_ofLp_natAdd]; rfl
    have hcomp : HasFDerivAt (blockLift Φ q₁)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi
            ![(1 / (1 + x.ofLp 0 ^ 2)) • fCoordCLM 2 0,
              (1 / (1 + x.ofLp 1 ^ 2)) • fCoordCLM 2 1,
              (2 * Real.arctan (x.ofLp 0) * (1 / (1 + x.ofLp 0 ^ 2))) • fCoordCLM 2 0])) x := by
      rw [heq]
      have hk0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (z.ofLp 0))
          ((1 / (1 + x.ofLp 0 ^ 2)) • fCoordCLM 2 0) x := by
        refine ((Real.hasDerivAt_arctan (x.ofLp 0)).comp_hasFDerivAt x
          (fHasFDerivAt_coord 0 x)).congr_fderiv ?_
        ext v; simp [fCoordCLM_apply, one_div]
      have hk1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (z.ofLp 1))
          ((1 / (1 + x.ofLp 1 ^ 2)) • fCoordCLM 2 1) x := by
        refine ((Real.hasDerivAt_arctan (x.ofLp 1)).comp_hasFDerivAt x
          (fHasFDerivAt_coord 1 x)).congr_fderiv ?_
        ext v; simp [fCoordCLM_apply, one_div]
      have hk2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (z.ofLp 0) ^ 2)
          ((2 * Real.arctan (x.ofLp 0) * (1 / (1 + x.ofLp 0 ^ 2))) • fCoordCLM 2 0) x := by
        refine (((Real.hasDerivAt_arctan (x.ofLp 0)).pow 2).comp_hasFDerivAt x
          (fHasFDerivAt_coord 0 x)).congr_fderiv ?_
        ext v; simp [fCoordCLM_apply, one_div]
      refine fHasFDerivAt_toLp
        ![(1 / (1 + x.ofLp 0 ^ 2)) • fCoordCLM 2 0,
          (1 / (1 + x.ofLp 1 ^ 2)) • fCoordCLM 2 1,
          (2 * Real.arctan (x.ofLp 0) * (1 / (1 + x.ofLp 0 ^ 2))) • fCoordCLM 2 0] fun k ↦ ?_
      fin_cases k <;> [exact hk0; exact hk1; exact hk2]
    rw [hcomp.fderiv]
    ext k; fin_cases k
    · change (1 / (1 + x.ofLp 0 ^ 2)) * (-(1 + x.ofLp 0 ^ 2) * Real.arctan (x.ofLp 0)) =
        ((matCLM (Matrix.diagonal ![-1, -2, -2])) (blockLift Φ q₁ x)).ofLp (Fin.castAdd 1 0)
      rw [matCLM_ofLp, Matrix.mulVec_diagonal, blockLift_apply, blockPairCLM_ofLp_castAdd]
      have hp : 1 + x.ofLp 0 ^ 2 ≠ 0 := by positivity
      change _ = (-1 : ℝ) * Real.arctan (x.ofLp 0); field_simp
    · change (1 / (1 + x.ofLp 1 ^ 2)) * (-2 * (1 + x.ofLp 1 ^ 2) * Real.arctan (x.ofLp 1)) =
        ((matCLM (Matrix.diagonal ![-1, -2, -2])) (blockLift Φ q₁ x)).ofLp (Fin.castAdd 1 1)
      rw [matCLM_ofLp, Matrix.mulVec_diagonal, blockLift_apply, blockPairCLM_ofLp_castAdd]
      have hp : 1 + x.ofLp 1 ^ 2 ≠ 0 := by positivity
      change _ = (-2 : ℝ) * Real.arctan (x.ofLp 1); field_simp
    · change (2 * Real.arctan (x.ofLp 0) * (1 / (1 + x.ofLp 0 ^ 2))) *
          (-(1 + x.ofLp 0 ^ 2) * Real.arctan (x.ofLp 0)) =
        ((matCLM (Matrix.diagonal ![-1, -2, -2])) (blockLift Φ q₁ x)).ofLp
          (Fin.natAdd 2 (0 : Fin 1))
      rw [matCLM_ofLp, Matrix.mulVec_diagonal, blockLift_apply, blockPairCLM_ofLp_natAdd]
      have hp : 1 + x.ofLp 0 ^ 2 ≠ 0 := by positivity
      change _ = (-2 : ℝ) * Real.arctan (x.ofLp 0) ^ 2; field_simp
  have hspan3 : ∀ x, h x = matCLM CBar (blockLift Φ q₁ x) := fun x ↦ by
    ext i; fin_cases i
    dsimp only [CBar]
    rw [matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_three, blockLift_apply]
    change _ = 0 * (blockPairCLM (Φ x, q₁ (Φ x))).ofLp (Fin.castAdd 1 0) +
      1 * (blockPairCLM (Φ x, q₁ (Φ x))).ofLp (Fin.castAdd 1 1) +
      1 * (blockPairCLM (Φ x, q₁ (Φ x))).ofLp (Fin.natAdd 2 (0 : Fin 1))
    rw [blockPairCLM_ofLp_castAdd, blockPairCLM_ofLp_castAdd, blockPairCLM_ofLp_natAdd]
    change Real.arctan (x.ofLp 1) + Real.arctan (x.ofLp 0) ^ 2 =
      0 * Real.arctan (x.ofLp 0) + 1 * Real.arctan (x.ofLp 1) + 1 * Real.arctan (x.ofLp 0) ^ 2
    ring
  obtain ⟨P1, P2, s1, s2, r1, r2, hs1, _, hs2, _, _, _, hsub, hsup, _⟩ :=
    theorem3_lifted_sandwich_sharp (T := 1) (by norm_num) (fPosDef_one 2) (fPosDef_one 1)
      continuousOn_const (fPosDef_one 2) 0 (fun x ↦ (fArctanPair_fderiv x).differentiableAt)
      fArctanPair_jacobian_unit (fun x ↦ (hq_fd (Φ x)).differentiableAt) hq_bound hLam hspan3
  have heig1 : IsKoopmanPrincipalEigOn (ex1Drift (-0.1) (-0.3) 1) Set.univ
      (ex1Lambda (-0.1) (-0.3)) (ex1Phi (-3.1)) := by
    have h4 := erratum_example1_eigenfunction_sign.2.2.2
    rwa [erratum_example1_eigenfunction_sign.2.1] at h4
  obtain ⟨Q1, Q2, t1, t2, u1, u2, _, _, _, _, _, _, hsub2, hsup2, _⟩ :=
    theorem3_lifted_bounds_eqdim (T := 1) (by norm_num) ex1R_posDef ex1Q_posDef continuousOn_const
      (fPosDef_one 2) 0 (fun _ _ ↦ rfl) heig1 (ex1_invertible_jacobian (-3.1))
  exact ⟨hnonspan, ⟨P1, P2, s1, s2, r1, r2, hs1, hs2, hsub, hsup⟩,
    ⟨Q1, Q2, t1, t2, u1, u2, hsub2, hsup2⟩⟩

end Papers.arxiv_2606_30487
