module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto G. Birgin, Alberto De Marchi,
and Patrick Mehlitz, "Elastically safeguarded augmented Lagrangian methods",
arXiv:2607.02697 (submitted 2026-07-02, updated 2026-07-07), https://arxiv.org/abs/2607.02697.
Original paper copyright (c) 2026 Ernesto G. Birgin, Alberto De Marchi, and Patrick Mehlitz,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_02697.Complexity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexamples for Printed-Source Discrepancies

Formal counterexamples on `EuclideanSpace ℝ (Fin 1)` (satisfying all standing and local
assumptions of `arXiv:2607.02697`, submitted `2026-07-02`, updated `2026-07-07`) witnessing five
statement discrepancies in the printed source:

1. **Example 3.14 and Remark 3.16 sign on `λ_min`**:
   Eq. (3.8) prints `-ρ̄_k λ_min` (and Remark 3.16 prints `-ϱ_k λ_min`), which makes the interval
   `[-ρ̄_k λ_min, ρ̄_k λ_max]` empty whenever `λ_max < -λ_min` and places `λ̂^0` outside both
   `ρ̄ Y_sg^h` and `ϱ₀ Y_sg^h` (`projection_neg_lamMin_counterexample`).
2. **Theorem 4.1 `max` vs `+` in Eq. (4.2)**:
   Combining `K(ε, δ_low)` and the penalty-update phase with `max` rather than addition
   underestimates the outer iteration count when `K` exceeds the second term
   (`complexity_outer_max_counterexample`).
3. **Theorem 4.1 outer ceiling `⌈·⌉` and Theorem 4.2 `N_tot`**:
   Taking `⌈·⌉` outside `(log(δ/c_viol)/log τ) N_upd` underestimates the outer count
   (`complexity_outer_ceil_counterexample`) and causes the cumulative inner iteration count at
   termination to exceed the stated `N_tot` bound (`total_count_iterations_ceil_counterexample`).
4. **Theorem 4.1 missing `υ₀ ϱ₀` in Term 1 of Eq. (4.3)**:
   Omitting `υ₀ ϱ₀` from the denominator of Term 1 underestimates `N_upd` when `υ₀` is large
   (`complexity_outer_term1_counterexample`, failing even after repairing `max` to `+` and moving
   `⌈·⌉` inside the product).
5. **Theorem 4.1 `K = 0` offset (`K` vs `max K 1`)**:
   Because `V_{-1} = +∞` forces `k = 0` to keep `υ₁ = υ₀`, replacing `max K 1` by `K` fails when
   `K = 0`, `N_upd ≥ 1`, and `δ < c_viol` (`complexity_outer_zero_K_counterexample`).

## Main declarations

- `Papers.arxiv_2607_02697.penUpdatesBoundOrig`,
  `Papers.arxiv_2607_02697.outerIterBoundOrig`,
  `Papers.arxiv_2607_02697.outerIterBoundHalfRepaired`,
  `Papers.arxiv_2607_02697.totalIterBoundOrig`,
  `Papers.arxiv_2607_02697.outerIterBoundZeroK`.
- `Papers.arxiv_2607_02697.projection_neg_lamMin_counterexample`,
  `Papers.arxiv_2607_02697.complexity_outer_max_counterexample`,
  `Papers.arxiv_2607_02697.complexity_outer_ceil_counterexample`,
  `Papers.arxiv_2607_02697.total_count_iterations_ceil_counterexample`,
  `Papers.arxiv_2607_02697.complexity_outer_term1_counterexample`,
  `Papers.arxiv_2607_02697.complexity_outer_zero_K_counterexample`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace Pointwise

namespace Papers.arxiv_2607_02697

/-! ### 1. Original Printed Complexity Formulas -/

section OriginalFormulas

/-- Original printed penalty-update bound omitting `υ₀ ϱ₀` from the denominator of the first
logarithmic term. -/
noncomputable def penUpdatesBoundOrig {n m l : ℕ} (alg : ElasticALM n m l)
    (cf cg ch delta deltaLow : ℝ) : ℕ :=
  let cD := cg * setExtent alg.safeG + ch * setExtent alg.safeH
  max
    (max
      (Nat.ceil (Real.log (deltaLow / (2 * cD)) / Real.log alg.eta))
      (Nat.ceil (Real.log (min 1 (deltaLow / (4 * cf)) / alg.upsilon0) / Real.log alg.gamma)))
    (Nat.ceil (Real.log (delta / (setExtent alg.safeG * alg.upsilon0 * alg.rho 0)) /
      Real.log alg.eta))

/-- Definitional unfolding of `penUpdatesBoundOrig`. -/
theorem penUpdatesBoundOrig_def {n m l : ℕ} (alg : ElasticALM n m l)
    (cf cg ch delta deltaLow : ℝ) :
    penUpdatesBoundOrig alg cf cg ch delta deltaLow =
      max
        (max
          (Nat.ceil (Real.log (deltaLow /
            (2 * (cg * setExtent alg.safeG + ch * setExtent alg.safeH))) / Real.log alg.eta))
          (Nat.ceil (Real.log (min 1 (deltaLow / (4 * cf)) / alg.upsilon0) / Real.log alg.gamma)))
        (Nat.ceil (Real.log (delta / (setExtent alg.safeG * alg.upsilon0 * alg.rho 0)) /
          Real.log alg.eta)) := rfl

/-- Original printed outer iteration bound taking `⌈max{K, (log(δ/c_viol)/log τ) N_upd}⌉`,
using `max` instead of `+` and placing the ceiling outside the product. -/
noncomputable def outerIterBoundOrig {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow : ℝ) : ℕ :=
  Nat.ceil (max (K : ℝ)
    ((Real.log (delta / cviol) / Real.log alg.tau) *
      (penUpdatesBoundOrig alg cf cg ch delta deltaLow : ℝ)))

/-- Definitional unfolding of `outerIterBoundOrig`. -/
theorem outerIterBoundOrig_def {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow : ℝ) :
    outerIterBoundOrig alg K cf cg ch cviol delta deltaLow =
      Nat.ceil (max (K : ℝ)
        ((Real.log (delta / cviol) / Real.log alg.tau) *
          (penUpdatesBoundOrig alg cf cg ch delta deltaLow : ℝ))) := rfl

/-- Partially repaired outer bound (`max K 1 + ...` with inner `Nat.ceil`), still using the
printed `penUpdatesBoundOrig` without `υ₀ ϱ₀` in Term 1. -/
noncomputable def outerIterBoundHalfRepaired {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow : ℝ) : ℕ :=
  max K 1 + penUpdatesBoundOrig alg cf cg ch delta deltaLow *
    Nat.ceil (Real.log (delta / cviol) / Real.log alg.tau)

/-- Definitional unfolding of `outerIterBoundHalfRepaired`. -/
theorem outerIterBoundHalfRepaired_def {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow : ℝ) :
    outerIterBoundHalfRepaired alg K cf cg ch cviol delta deltaLow =
      max K 1 + penUpdatesBoundOrig alg cf cg ch delta deltaLow *
        Nat.ceil (Real.log (delta / cviol) / Real.log alg.tau) := rfl

/-- Original printed total inner-iteration bound evaluated using `outerIterBoundOrig`. -/
noncomputable def totalIterBoundOrig {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow cin eps0 gammaEps : ℝ) : ℕ :=
  let N := outerIterBoundOrig alg K cf cg ch cviol delta deltaLow
  let theta := (alg.gamma * gammaEps)⁻¹ ^ 2
  Nat.ceil ((cin / (alg.upsilon0 * eps0) ^ 2) * ((theta ^ (N + 1) - 1) / (theta - 1)))

/-- Definitional unfolding of `totalIterBoundOrig`. -/
theorem totalIterBoundOrig_def {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow cin eps0 gammaEps : ℝ) :
    totalIterBoundOrig alg K cf cg ch cviol delta deltaLow cin eps0 gammaEps =
      Nat.ceil ((cin / (alg.upsilon0 * eps0) ^ 2) *
        ((((alg.gamma * gammaEps)⁻¹ ^ 2) ^
            (outerIterBoundOrig alg K cf cg ch cviol delta deltaLow + 1) - 1) /
          (((alg.gamma * gammaEps)⁻¹ ^ 2) - 1))) := rfl

/-- Outer bound with `+`, inner `Nat.ceil`, and `penUpdatesBound`, but using bare `K` rather
than `max K 1`. -/
noncomputable def outerIterBoundZeroK {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow : ℝ) : ℕ :=
  K + penUpdatesBound alg cf cg ch delta deltaLow *
    Nat.ceil (Real.log (delta / cviol) / Real.log alg.tau)

/-- Definitional unfolding of `outerIterBoundZeroK`. -/
theorem outerIterBoundZeroK_def {n m l : ℕ} (alg : ElasticALM n m l) (K : ℕ)
    (cf cg ch cviol delta deltaLow : ℝ) :
    outerIterBoundZeroK alg K cf cg ch cviol delta deltaLow =
      K + penUpdatesBound alg cf cg ch delta deltaLow *
        Nat.ceil (Real.log (delta / cviol) / Real.log alg.tau) := rfl

end OriginalFormulas

/-! ### 2. Shared `EuclideanSpace ℝ (Fin 1)` Infrastructure -/

section OneDimHelpers

private noncomputable def toLp1CLMErr (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ L)

private lemma toLp1CLMErr_apply (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) : toLp1CLMErr L x i = L x := rfl

private lemma isCompact_boxSet_fin1 (a b : ℝ) :
    IsCompact (boxSet (WithLp.toLp 2 (fun _ : Fin 1 ↦ a))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ b))) := by
  have heq : boxSet (WithLp.toLp 2 (fun _ : Fin 1 ↦ a))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ b)) =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm '' Set.pi Set.univ (fun _ ↦ Set.Icc a b) := by
    ext v
    simp only [mem_boxSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left]
    constructor
    · intro hv; exact ⟨WithLp.ofLp v, fun i ↦ hv i, rfl⟩
    · rintro ⟨w, hw, rfl⟩ i; exact hw i
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous

private lemma setExtent_Icc_fin1 {a b : ℝ} (hab : a ≤ b) :
    setExtent (boxSet (WithLp.toLp 2 (fun _ : Fin 1 ↦ a))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ b))) = max |a| |b| := by
  have hcomp := isCompact_boxSet_fin1 a b
  have hne : (boxSet (WithLp.toLp 2 (fun _ : Fin 1 ↦ a))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ b))).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ ↦ a), fun _ ↦ ⟨le_rfl, hab⟩⟩
  have hbdd : BddAbove (norm '' boxSet (WithLp.toLp 2 (fun _ : Fin 1 ↦ a))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ b))) :=
    (hcomp.image continuous_norm).bddAbove
  have hnorm_eq : ∀ t : ℝ, ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ t)‖ = |t| := fun t ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [setExtent_def]
  refine le_antisymm (csSup_le (hne.image norm) ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    have hv0 := hv 0
    have heq_v : v = WithLp.toLp 2 (fun _ : Fin 1 ↦ v 0) := by
      ext i; fin_cases i; rfl
    rw [heq_v, hnorm_eq]
    exact abs_le_max_abs_abs hv0.1 hv0.2
  · refine max_le ?_ ?_
    · rw [← hnorm_eq a]
      exact le_csSup hbdd ⟨_, fun _ ↦ ⟨le_rfl, hab⟩, rfl⟩
    · rw [← hnorm_eq b]
      exact le_csSup hbdd ⟨_, fun _ ↦ ⟨hab, le_rfl⟩, rfl⟩

private noncomputable def linNLP1 (cf : ℝ) : NLP 1 1 1 :=
  { f := fun x ↦ cf * x 0
    g := fun _ ↦ WithLp.toLp 2 (fun _ ↦ -1)
    h := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 0) }

private lemma linNLP1_contDiff (cf : ℝ) :
    ContDiff ℝ 1 (linNLP1 cf).f ∧ ContDiff ℝ 1 (linNLP1 cf).g ∧ ContDiff ℝ 1 (linNLP1 cf).h := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hf_eq : (linNLP1 cf).f = cf • p0 := by
    ext x; simp [linNLP1, p0, smul_eq_mul]
  have hh_eq : (linNLP1 cf).h = toLp1CLMErr p0 := by
    ext x i; simp [linNLP1, toLp1CLMErr_apply, p0]
  refine ⟨?_, contDiff_const, ?_⟩
  · rw [hf_eq]; exact (cf • p0).contDiff
  · rw [hh_eq]; exact (toLp1CLMErr p0).contDiff

private lemma linNLP1_gradient_f (cf : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (linNLP1 cf).f x = WithLp.toLp 2 (fun _ ↦ cf) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfd : HasGradientAt (linNLP1 cf).f (WithLp.toLp 2 (fun _ ↦ cf)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf_eq : (linNLP1 cf).f = cf • p0 := by
      ext y; simp [linNLP1, p0, smul_eq_mul]
    rw [hf_eq]
    convert (cf • p0).hasFDerivAt (x := x) using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, p0, mul_comm]
  exact hfd.gradient

private lemma linNLP1_fderiv_g (cf : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (linNLP1 cf).g x = 0 := by
  have heq : (linNLP1 cf).g = Function.const (EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) := rfl
  rw [heq, fderiv_const]
  rfl

private lemma linNLP1_fderiv_h (cf : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (linNLP1 cf).h x = toLp1CLMErr (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hh_eq : (linNLP1 cf).h = toLp1CLMErr p0 := by
    ext y i; simp [linNLP1, toLp1CLMErr_apply, p0]
  rw [hh_eq]
  exact (toLp1CLMErr p0).hasFDerivAt.fderiv

private lemma linNLP1_norm_deriv_bounds (cf : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (linNLP1 cf).f x‖ = |cf| ∧
    ‖fderiv ℝ (linNLP1 cf).g x‖ = 0 ∧
    ‖fderiv ℝ (linNLP1 cf).h x‖ ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [linNLP1_gradient_f, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Real.sqrt_sq_eq_abs]
  · rw [linNLP1_fderiv_g, norm_zero]
  · rw [linNLP1_fderiv_h]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    have hsq : ‖toLp1CLMErr (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w‖ = |w 0| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [toLp1CLMErr_apply, Real.sqrt_sq_eq_abs]
    rw [hsq, one_mul]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0

private lemma linNLP1_residual_eq (alg : ElasticALM 1 1 1) (cf : ℝ) (hp : alg.prob = linNLP1 cf)
    (hmu : ∀ k, alg.muHat k = 0) (k : ℕ) :
    alg.residual k = ‖alg.prob.h (alg.x k)‖ := by
  rw [alg.residual_eq_max_norm_coordMax k]
  have h1 : coordMax (alg.prob.g (alg.x k)) (-(alg.upsilon k • alg.muHat k)) = 0 := by
    ext i; simp [hp, hmu k, linNLP1]
  rw [h1, norm_zero, max_eq_right (norm_nonneg _)]

private lemma linNLP1_norm_h_val (cf v : ℝ) :
    ‖(linNLP1 cf).h (WithLp.toLp 2 (fun _ : Fin 1 ↦ v))‖ = |v| := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp [linNLP1, Real.sqrt_sq_eq_abs]

private lemma linNLP1_isApproxStationary (cf upsilon lamHatVal : ℝ) (hu : 0 < upsilon)
    (eps : ℝ) (heps : 0 ≤ eps) :
    (linNLP1 cf).IsApproxStationary upsilon 0 (WithLp.toLp 2 (fun _ ↦ lamHatVal)) eps
      (WithLp.toLp 2 (fun _ ↦ -(upsilon * (cf + lamHatVal)))) := by
  let pt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -(upsilon * (cf + lamHatVal)))
  have hcd := linNLP1_contDiff cf
  have hf_d := (hcd.1.differentiable one_ne_zero) pt
  have hg_d := (hcd.2.1.differentiable one_ne_zero) pt
  have hh_d := (hcd.2.2.differentiable one_ne_zero) pt
  rw [NLP.isApproxStationary_iff]
  change ‖gradient (fun y ↦ (linNLP1 cf).augLag upsilon y 0
    (WithLp.toLp 2 (fun _ ↦ lamHatVal))) pt‖ ≤ eps
  rw [(linNLP1 cf).gradient_augLag hu 0 (WithLp.toLp 2 (fun _ ↦ lamHatVal)) hf_d hg_d hh_d]
  have hg_arg : coordMax 0 ((0 : EuclideanSpace ℝ (Fin 1)) +
      upsilon⁻¹ • (linNLP1 cf).g pt) = 0 := by
    ext i
    simp only [coordMax_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, linNLP1, zero_add]
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hu.le) (by norm_num))
  have hh_arg : WithLp.toLp 2 (fun _ : Fin 1 ↦ lamHatVal) + upsilon⁻¹ • (linNLP1 cf).h pt =
      WithLp.toLp 2 (fun _ ↦ -cf) := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, linNLP1, pt]
    field_simp [hu.ne']
    ring
  rw [hg_arg, hh_arg, map_zero, add_zero]
  have hzero : gradient (linNLP1 cf).f pt +
      (fderiv ℝ (linNLP1 cf).h pt).adjoint (WithLp.toLp 2 (fun _ ↦ -cf)) = 0 := by
    apply ext_inner_right ℝ; intro w
    rw [inner_zero_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      linNLP1_gradient_f, linNLP1_fderiv_h]
    simp [PiLp.inner_apply, toLp1CLMErr_apply]
  rw [hzero, norm_zero]
  exact heps

private lemma linNLP1_gradient_feasMeas (cf : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (linNLP1 cf).feasMeas x = WithLp.toLp 2 (fun _ ↦ x 0) := by
  have hcd := linNLP1_contDiff cf
  rw [(linNLP1 cf).gradient_feasMeas ((hcd.2.1.differentiable one_ne_zero) x)
    ((hcd.2.2.differentiable one_ne_zero) x)]
  have hcm : coordMax 0 ((linNLP1 cf).g x) = 0 := by
    ext i; simp [linNLP1]
  rw [hcm, map_zero, zero_add]
  apply ext_inner_right ℝ; intro w
  rw [ContinuousLinearMap.adjoint_inner_left, linNLP1_fderiv_h]
  simp [PiLp.inner_apply, toLp1CLMErr_apply, linNLP1]

private lemma linNLP1_not_stop_of_gt (cf xVal delta deltaLow epsilon : ℝ)
    (mu lam : EuclideanSpace ℝ (Fin 1)) (hgt_d : delta < |xVal|) (hgt_dl : deltaLow < |xVal|) :
    let x := WithLp.toLp 2 (fun _ : Fin 1 ↦ xVal)
    ¬ (linNLP1 cf).IsApproxKKTTol x mu lam epsilon delta ∧
      ¬ (linNLP1 cf).IsApproxFeasStatTol x delta deltaLow := by
  intro x
  have hnorm_h : ‖WithLp.ofLp ((linNLP1 cf).h x)‖ = |xVal| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg xVal)).2 fun i ↦ ?_) ?_
    · simp [linNLP1, x, Real.norm_eq_abs]
    · simp [linNLP1, x, Real.norm_eq_abs]
  have hgrad_f : ‖gradient (linNLP1 cf).feasMeas x‖ = |xVal| := by
    rw [linNLP1_gradient_feasMeas, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [x, Real.sqrt_sq_eq_abs]
  constructor
  · rintro ⟨-, -, -, hh, -⟩
    linarith [hnorm_h]
  · rintro ⟨hgF, -⟩
    linarith [hgrad_f]

private lemma ceil_log_div_le_of_pow_lt {a b : ℝ} {N : ℕ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hpow : a ^ N < b) :
    Nat.ceil (Real.log b / Real.log a) ≤ N := by
  refine Nat.ceil_le.2 ?_
  have hlog_a : Real.log a < 0 := Real.log_neg ha ha1
  have hmul : (N : ℝ) * Real.log a < Real.log b := by
    rw [← Real.log_pow, Real.log_lt_log_iff (pow_pos ha N) hb]
    exact hpow
  exact (div_le_iff_of_neg hlog_a).2 hmul.le

private lemma ceil_log_div_eq_zero_of_one_le {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 1 ≤ b) :
    Nat.ceil (Real.log b / Real.log a) = 0 := by
  refine Nat.ceil_eq_zero.2 ?_
  exact div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hb) (Real.log_neg ha ha1).le

private lemma ceil_log_div_pos_lt_one {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : a < b) (hb1 : b < 1) :
    0 < Real.log b / Real.log a ∧ Real.log b / Real.log a < 1 := by
  have hlog_a : Real.log a < 0 := Real.log_neg ha ha1
  have hlog_b : Real.log b < 0 := Real.log_neg (ha.trans hb) hb1
  refine ⟨div_pos_of_neg_of_neg hlog_b hlog_a, ?_⟩
  rw [div_lt_one_of_neg hlog_a]
  exact Real.log_lt_log ha hb

end OneDimHelpers

/-! ### 3. Note 1: Example 3.14 and Remark 3.16 Sign on `λ_min` -/

section Erratum1

/-- Counterexample to the negative-sign lower projection bound on `λ_min`: with valid
safeguarding intervals `Y_sg^g = [0, 1]` and `Y_sg^h = [-2, 1]` (`λ_min < 0 < λ_max`),
`barRho = 1 > 0`, and a genuine `ElasticALM 1 1 1` trajectory (`ϱ₀ = 1`, `C^1` functions,
exact subproblem stationarity), using `-(min (ϱ_0) barRho • λ_min)` or `-(ϱ_0 • λ_min)` puts
`λ̂^0 = 2` outside both `ϱ_0 Y_sg^h` and `barRho Y_sg^h` for every prior multiplier `λ^{-1}` and
makes `[-(min (ϱ_0) barRho • λ_min), min (ϱ_0) barRho • λ_max]` empty. -/
theorem projection_neg_lamMin_counterexample :
    ∃ (alg : ElasticALM 1 1 1) (muMax lamMin lamMax : EuclideanSpace ℝ (Fin 1)) (barRho : ℝ),
      alg.IsElasticALM ∧
      ContDiff ℝ 1 alg.prob.f ∧ ContDiff ℝ 1 alg.prob.g ∧ ContDiff ℝ 1 alg.prob.h ∧
      (∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k) 0
        (alg.x k)) ∧
      (∀ i, 0 < muMax i) ∧ (∀ j, lamMin j < 0) ∧ (∀ j, 0 < lamMax j) ∧ 0 < barRho ∧
      alg.safeG = boxSet 0 muMax ∧ alg.safeH = boxSet lamMin lamMax ∧
      boxSet (-(min (alg.rho 0) barRho • lamMin)) (min (alg.rho 0) barRho • lamMax) = ∅ ∧
      ∀ lamPrev : EuclideanSpace ℝ (Fin 1),
        let lamHatEx := coordMax (-(min (alg.rho 0) barRho • lamMin))
          (coordMin lamPrev (min (alg.rho 0) barRho • lamMax))
        let lamHatRem := coordMax (-(alg.rho 0 • lamMin))
          (coordMin lamPrev (alg.rho 0 • lamMax))
        lamHatEx ∉ alg.rho 0 • alg.safeH ∧ lamHatEx ∉ barRho • alg.safeH ∧
        lamHatRem ∉ alg.rho 0 • alg.safeH := by
  let muMax : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let lamMin : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -2)
  let lamMax : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let safeG : Set (EuclideanSpace ℝ (Fin 1)) := boxSet 0 muMax
  let safeH : Set (EuclideanSpace ℝ (Fin 1)) := boxSet lamMin lamMax
  let alg : ElasticALM 1 1 1 :=
    { prob := linNLP1 0
      upsilon0 := 1
      safeG := safeG
      safeH := safeH
      tau := 1 / 2
      gamma := 1 / 4
      eta := 3 / 8
      x := fun _ ↦ 0
      muHat := fun _ ↦ 0
      lamHat := fun _ ↦ 0
      upsilon := fun _ ↦ 1
      rho := fun _ ↦ 1 }
  have hcd := linNLP1_contDiff 0
  have hAlg : alg.IsElasticALM := by
    refine ⟨one_pos, ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, ?_,
      ⟨0, fun _ ↦ ⟨by norm_num [lamMin], by norm_num [lamMax]⟩⟩, ?_,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩,
      rfl, rfl, fun _ ↦ ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, one_smul _ _⟩,
        ⟨0, fun _ ↦ ⟨by norm_num [lamMin], by norm_num [lamMax]⟩, one_smul _ _⟩⟩,
      fun k ↦ ?_⟩
    · exact isCompact_boxSet_fin1 0 1
    · exact isCompact_boxSet_fin1 (-2) 1
    · dsimp only [alg]
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · have hres0 : alg.residual k = 0 := by
        rw [linNLP1_residual_eq alg 0 rfl (fun _ ↦ rfl) k]
        have h2 : alg.prob.h (alg.x k) = 0 := by ext i; simp [alg, linNLP1]
        rw [h2, norm_zero]
      by_cases hk0 : k = 0
      · simp [hk0, alg]
      · have hle : alg.residual k ≤ alg.tau * alg.residual (k - 1) := by
          rw [hres0, ElasticALM.residual_def]
          exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_of_le_right (norm_nonneg _))
        rw [ite_eq_left (Or.inr hle)]
        exact ⟨rfl, rfl⟩
  have hsub : ∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k) 0
      (alg.x k) := fun k ↦ by
    have hstat := linNLP1_isApproxStationary 0 1 0 one_pos 0 le_rfl
    have hpt : WithLp.toLp 2 (fun _ : Fin 1 ↦ -((1 : ℝ) * (0 + 0))) =
        (0 : EuclideanSpace ℝ (Fin 1)) := by ext i; simp
    have hlam : WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext i; simp
    rwa [hpt, hlam] at hstat
  refine ⟨alg, muMax, lamMin, lamMax, 1, hAlg, hcd.1, hcd.2.1, hcd.2.2, hsub,
    fun _ ↦ by norm_num [muMax], fun _ ↦ by norm_num [lamMin], fun _ ↦ by norm_num [lamMax],
    one_pos, ?_, rfl, ?_, fun lamPrev ↦ ?_⟩
  · simp [safeG, muMax]; rfl
  · ext v
    simp only [mem_boxSet_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_and]
    refine ⟨0, fun h1 h2 ↦ ?_⟩
    simp only [alg, PiLp.smul_apply, smul_eq_mul, lamMin, lamMax, PiLp.neg_apply, min_self]
      at h1 h2
    linarith
  · simp only [alg, one_smul]
    have hval : coordMax (-lamMin) (coordMin lamPrev lamMax) = WithLp.toLp 2 (fun _ ↦ 2) := by
      ext i; fin_cases i
      simp only [coordMax_apply, PiLp.neg_apply, coordMin_apply, lamMin, lamMax]
      have hmin : min (lamPrev 0) 1 ≤ 2 := (min_le_right _ _).trans (by norm_num)
      norm_num at *
    have hnot : WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) ∉ safeH := by
      intro hv
      have hv0 := (hv 0).2
      norm_num [lamMax] at hv0
    refine ⟨?_, ?_, ?_⟩ <;> simpa [hval, min_self, one_smul] using hnot

end Erratum1

/-! ### 4. Note 2: `max` vs `+` in Outer Complexity Bound -/

section Erratum2

private noncomputable def maxWitnessUps (k : ℕ) : ℝ :=
  if k < 100 then 1 else (1 / 2 : ℝ) ^ ((k - 99) / 2)

private noncomputable def maxWitnessRho (k : ℕ) : ℝ :=
  if k < 100 then 1 else (6 / 5 : ℝ) ^ ((k - 99) / 2)

private noncomputable def maxWitnessX (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if k < 100 then 0 else WithLp.toLp 2 (fun _ ↦ -10 * maxWitnessUps k)

private noncomputable def maxWitnessAlg : ElasticALM 1 1 1 :=
  { prob := linNLP1 10
    upsilon0 := 1
    safeG := boxSet (WithLp.toLp 2 (fun _ ↦ 0)) (WithLp.toLp 2 (fun _ ↦ 1))
    safeH := boxSet (WithLp.toLp 2 (fun _ ↦ -1)) (WithLp.toLp 2 (fun _ ↦ 1))
    tau := 1 / 2
    gamma := 1 / 2
    eta := 3 / 5
    x := maxWitnessX
    muHat := fun _ ↦ 0
    lamHat := fun _ ↦ 0
    upsilon := maxWitnessUps
    rho := maxWitnessRho }

private lemma maxWitnessUps_pos (k : ℕ) : 0 < maxWitnessUps k := by
  dsimp only [maxWitnessUps]; split_ifs <;> positivity

private lemma maxWitnessUps_le (k : ℕ) : maxWitnessUps k ≤ 1 := by
  dsimp only [maxWitnessUps]; split_ifs
  · exact le_rfl
  · exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma maxWitnessAlg_residual_eq (k : ℕ) :
    maxWitnessAlg.residual k = if k < 100 then 0 else 10 * maxWitnessUps k := by
  rw [linNLP1_residual_eq maxWitnessAlg 10 rfl (fun _ ↦ rfl) k]
  dsimp only [maxWitnessAlg, maxWitnessX]
  split_ifs with hk
  · have hz : (linNLP1 10).h 0 = 0 := by ext i; simp [linNLP1]
    rw [hz, norm_zero]
  · rw [linNLP1_norm_h_val, abs_of_neg (by linarith [maxWitnessUps_pos k])]
    ring

private lemma maxWitnessAlg_isElasticALM : maxWitnessAlg.IsElasticALM := by
  refine ⟨one_pos, ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, isCompact_boxSet_fin1 0 1,
    ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩, isCompact_boxSet_fin1 (-1) 1,
    ⟨by dsimp only [maxWitnessAlg]; norm_num, by dsimp only [maxWitnessAlg]; norm_num⟩,
    ⟨by dsimp only [maxWitnessAlg]; norm_num, by dsimp only [maxWitnessAlg]; norm_num⟩,
    ⟨by dsimp only [maxWitnessAlg]; norm_num, ?_⟩,
    rfl, rfl, fun k ↦ ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, smul_zero _⟩,
      ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩, smul_zero _⟩⟩, fun k ↦ ?_⟩
  · dsimp only [maxWitnessAlg]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · by_cases hk0 : k = 0
    · subst hk0; simp [maxWitnessAlg, maxWitnessUps, maxWitnessRho]
    · by_cases hk99 : k < 99
      · have hle : maxWitnessAlg.residual k ≤
            maxWitnessAlg.tau * maxWitnessAlg.residual (k - 1) := by
          rw [maxWitnessAlg_residual_eq k, maxWitnessAlg_residual_eq (k - 1)]
          split_ifs <;> try omega
          simp
        rw [ite_eq_left (Or.inr hle)]
        dsimp only [maxWitnessAlg, maxWitnessUps, maxWitnessRho]
        split_ifs <;> try omega
        exact ⟨rfl, rfl⟩
      · by_cases hk99eq : k = 99
        · subst hk99eq
          have hle : maxWitnessAlg.residual 99 ≤
              maxWitnessAlg.tau * maxWitnessAlg.residual 98 := by
            rw [maxWitnessAlg_residual_eq 99, maxWitnessAlg_residual_eq 98]; norm_num
          rw [ite_eq_left (Or.inr hle)]
          simp [maxWitnessAlg, maxWitnessUps, maxWitnessRho]
        · by_cases hk100 : k = 100
          · subst hk100
            have hnot : ¬ (maxWitnessAlg.residual 100 ≤
                maxWitnessAlg.tau * maxWitnessAlg.residual 99) := by
              rw [maxWitnessAlg_residual_eq 100, maxWitnessAlg_residual_eq 99]
              norm_num [maxWitnessAlg, maxWitnessUps]
            rw [ite_eq_right (not_or.2 ⟨hk0, hnot⟩)]
            simp [maxWitnessAlg, maxWitnessUps, maxWitnessRho]; norm_num
          · have hkgt : 100 < k := by omega
            rcases Nat.even_or_odd (k - 101) with ⟨q, hq⟩ | ⟨q, hq⟩
            · have hle : maxWitnessAlg.residual k ≤
                  maxWitnessAlg.tau * maxWitnessAlg.residual (k - 1) := by
                rw [maxWitnessAlg_residual_eq k, maxWitnessAlg_residual_eq (k - 1)]
                dsimp only [maxWitnessAlg, maxWitnessUps]
                split_ifs <;> try omega
                rw [show k - 99 = 2 * (q + 1) by omega,
                  show k - 1 - 99 = 2 * q + 1 by omega,
                  show (2 * (q + 1)) / 2 = q + 1 by omega, show (2 * q + 1) / 2 = q by omega,
                  pow_succ']
                linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) q]
              rw [ite_eq_left (Or.inr hle)]
              dsimp only [maxWitnessAlg, maxWitnessUps, maxWitnessRho]
              split_ifs <;> try omega
              rw [show k + 1 - 99 = 2 * q + 3 by omega,
                show k - 99 = 2 * q + 2 by omega,
                show (2 * q + 3) / 2 = q + 1 by omega, show (2 * q + 2) / 2 = q + 1 by omega]
              exact ⟨rfl, rfl⟩
            · have hnot : ¬ (maxWitnessAlg.residual k ≤
                  maxWitnessAlg.tau * maxWitnessAlg.residual (k - 1)) := by
                rw [maxWitnessAlg_residual_eq k, maxWitnessAlg_residual_eq (k - 1)]
                dsimp only [maxWitnessAlg, maxWitnessUps]
                split_ifs <;> try omega
                rw [show k - 99 = 2 * (q + 1) + 1 by omega,
                  show k - 1 - 99 = 2 * (q + 1) by omega,
                  show (2 * (q + 1) + 1) / 2 = q + 1 by omega,
                  show (2 * (q + 1)) / 2 = q + 1 by omega]
                linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (q + 1)]
              rw [ite_eq_right (not_or.2 ⟨hk0, hnot⟩)]
              dsimp only [maxWitnessAlg, maxWitnessUps, maxWitnessRho]
              split_ifs <;> try omega
              rw [show k + 1 - 99 = 2 * (q + 2) by omega,
                show k - 99 = 2 * (q + 1) + 1 by omega,
                show (2 * (q + 2)) / 2 = q + 2 by omega,
                show (2 * (q + 1) + 1) / 2 = q + 1 by omega,
                pow_succ']
              constructor <;> ring

private lemma maxWitnessAlg_outerIterBoundOrig :
    setExtent maxWitnessAlg.safeG = 1 ∧ setExtent maxWitnessAlg.safeH = 1 ∧
    outerIterBoundOrig maxWitnessAlg 100 10 1 1 10 1 (1 / 2) = 100 := by
  have hextG : setExtent maxWitnessAlg.safeG = 1 := by
    dsimp only [maxWitnessAlg]; rw [setExtent_Icc_fin1 zero_le_one]; norm_num
  have hextH : setExtent maxWitnessAlg.safeH = 1 := by
    dsimp only [maxWitnessAlg]; rw [setExtent_Icc_fin1 (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num
  refine ⟨hextG, hextH, ?_⟩
  rw [outerIterBoundOrig_def]
  have hupd_le : penUpdatesBoundOrig maxWitnessAlg 10 1 1 1 (1 / 2) ≤ 7 := by
    rw [penUpdatesBoundOrig_def, hextG, hextH]
    dsimp only [maxWitnessAlg, maxWitnessRho]
    refine max_le (max_le ?_ ?_) ?_
    · exact ceil_log_div_le_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact ceil_log_div_le_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [ceil_log_div_eq_zero_of_one_le (by norm_num) (by norm_num) (by norm_num)]
      exact Nat.zero_le _
  have hlog4 : Real.log (1 / 10 : ℝ) / Real.log (1 / 2) < 4 := by
    have h1 : (4 : ℝ) * Real.log (1 / 2) < Real.log (1 / 10) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
        Real.log_lt_log_iff (by norm_num) (by norm_num)]
      norm_num
    exact (div_lt_iff_of_neg (Real.log_neg (by norm_num) (by norm_num))).2 h1
  have hprod_le : (Real.log ((1 : ℝ) / 10) / Real.log maxWitnessAlg.tau) *
      (penUpdatesBoundOrig maxWitnessAlg 10 1 1 1 (1 / 2) : ℝ) ≤ 100 := by
    have hcast : (penUpdatesBoundOrig maxWitnessAlg 10 1 1 1 (1 / 2) : ℝ) ≤ 7 := by
      exact_mod_cast hupd_le
    have hmul := mul_le_mul hlog4.le hcast (Nat.cast_nonneg _) (by norm_num)
    exact hmul.trans (by norm_num)
  rw [Nat.cast_ofNat, max_eq_left hprod_le]
  exact Nat.ceil_natCast 100

/-- Counterexample showing that combining `K` and `(log(δ/c_viol)/log τ) N_upd` via `max`
rather than `+` fails: on a genuine `ElasticALM 1 1 1` instance (`ε, δ > 0`, `δ_low ∈ (0, δ]`,
`C^1` functions, `ε_k → 0`, all boundedness conditions with `c_D > 0` and `extent(safeG) > 0`),
`outerIterBoundOrig = 100`, yet neither stopping condition holds for any `k ≤ 100`. -/
theorem complexity_outer_max_counterexample :
    ∃ (alg : ElasticALM 1 1 1) (K : ℕ) (eps : ℕ → ℝ)
      (epsilon delta deltaLow cf cg ch cviol : ℝ),
      alg.IsElasticALM ∧
      ContDiff ℝ 1 alg.prob.f ∧ ContDiff ℝ 1 alg.prob.g ∧ ContDiff ℝ 1 alg.prob.h ∧
      0 < epsilon ∧ 0 < delta ∧ deltaLow ∈ Set.Ioc 0 delta ∧
      0 < cf ∧ 0 < cg ∧ 0 < ch ∧ 0 < cviol ∧
      0 < setExtent alg.safeG ∧ 0 < cg * setExtent alg.safeG + ch * setExtent alg.safeH ∧
      Tendsto eps atTop (𝓝 0) ∧
      (∀ k ≥ K, eps k ≤ min epsilon (deltaLow / 4)) ∧
      (∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
        (eps k) (alg.x k)) ∧
      (∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ cf) ∧
      (∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ cg) ∧
      (∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ ch) ∧
      (∀ k, alg.residual k ≤ cviol) ∧
      outerIterBoundOrig alg K cf cg ch cviol delta deltaLow = 100 ∧
      ∀ k ≤ outerIterBoundOrig alg K cf cg ch cviol delta deltaLow,
        ¬ alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta ∧
        ¬ alg.prob.IsApproxFeasStatTol (alg.x k) delta deltaLow := by
  let eps : ℕ → ℝ := fun k ↦ if k < 100 then 10 else 0
  have hcd := linNLP1_contDiff 10
  have hp := maxWitnessAlg_outerIterBoundOrig
  have heps_tend : Tendsto eps atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, eventually_atTop]
    exact ⟨100, fun k hk ↦ by simp [eps, show ¬ k < 100 by omega]⟩
  have hsub : ∀ k, maxWitnessAlg.prob.IsApproxStationary (maxWitnessAlg.upsilon k)
      (maxWitnessAlg.muHat k) (maxWitnessAlg.lamHat k) (eps k) (maxWitnessAlg.x k) := fun k ↦ by
    by_cases hk : k < 100
    · have hf_d := (hcd.1.differentiable one_ne_zero) (0 : EuclideanSpace ℝ (Fin 1))
      have hg_d := (hcd.2.1.differentiable one_ne_zero) (0 : EuclideanSpace ℝ (Fin 1))
      have hh_d := (hcd.2.2.differentiable one_ne_zero) (0 : EuclideanSpace ℝ (Fin 1))
      rw [NLP.isApproxStationary_iff]
      simp only [maxWitnessAlg, maxWitnessX, ite_eq_left hk, eps, maxWitnessUps]
      rw [(linNLP1 10).gradient_augLag one_pos 0 0 hf_d hg_d hh_d]
      have hg_arg : coordMax 0 ((0 : EuclideanSpace ℝ (Fin 1)) +
          (1 : ℝ)⁻¹ • (linNLP1 10).g 0) = 0 := by
        ext i; simp [linNLP1]
      have hh_arg : (0 : EuclideanSpace ℝ (Fin 1)) + (1 : ℝ)⁻¹ • (linNLP1 10).h 0 = 0 := by
        ext i; simp [linNLP1]
      rw [hg_arg, hh_arg, map_zero, map_zero, add_zero, add_zero,
        (linNLP1_norm_deriv_bounds 10 0).1]
      norm_num
    · have hst := linNLP1_isApproxStationary 10 (maxWitnessUps k) 0 (maxWitnessUps_pos k) 0 le_rfl
      have hlam0 : WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext i; simp
      have hpt : WithLp.toLp 2 (fun _ : Fin 1 ↦ -(maxWitnessUps k * (10 + 0))) =
          maxWitnessX k := by
        dsimp only [maxWitnessX]
        rw [ite_eq_right hk]
        ext i; simp; ring
      have he0 : eps k = 0 := by simp [eps, hk]
      change (linNLP1 10).IsApproxStationary (maxWitnessUps k) 0 0 (eps k) (maxWitnessX k)
      rw [he0, ← hpt, ← hlam0]
      exact hst
  refine ⟨maxWitnessAlg, 100, eps, 1, 1, 1 / 2, 10, 1, 1, 10, maxWitnessAlg_isElasticALM,
    hcd.1, hcd.2.1, hcd.2.2, one_pos, one_pos, ⟨by norm_num, by norm_num⟩, by norm_num,
    one_pos, one_pos, by norm_num, by rw [hp.1]; exact one_pos, by rw [hp.1, hp.2.1]; norm_num,
    heps_tend, fun k hk ↦ by simp [eps, show ¬ k < 100 by omega]; norm_num, hsub,
    fun k ↦ by
      dsimp only [maxWitnessAlg]
      rw [(linNLP1_norm_deriv_bounds 10 (maxWitnessX k)).1]; norm_num,
    fun k ↦ by
      dsimp only [maxWitnessAlg]
      rw [(linNLP1_norm_deriv_bounds 10 (maxWitnessX k)).2.1]; norm_num,
    fun k ↦ (linNLP1_norm_deriv_bounds 10 (maxWitnessAlg.x k)).2.2,
    fun k ↦ by
      rw [maxWitnessAlg_residual_eq k]; split_ifs <;> [norm_num; linarith [maxWitnessUps_le k]],
    hp.2.2, fun k hk ↦ ?_⟩
  rw [hp.2.2] at hk
  rcases hk.lt_or_eq with hk_lt | rfl
  · constructor
    · rintro ⟨-, hgrad, -, -, -⟩
      have heq0 : maxWitnessAlg.x k = 0 := ite_eq_left hk_lt
      have hμ0 : maxWitnessAlg.mu k = 0 := by
        dsimp only [maxWitnessAlg]; ext i; simp [ElasticALM.mu_def, ElasticALM.z_def, linNLP1]
      have hlam0 : maxWitnessAlg.lam k = 0 := by
        rw [ElasticALM.lam_def, heq0]; ext i; simp [maxWitnessAlg, linNLP1]
      rw [heq0, hμ0, hlam0] at hgrad
      dsimp only [maxWitnessAlg] at hgrad
      have hfd := hcd.1.differentiable one_ne_zero (0 : EuclideanSpace ℝ (Fin 1))
      have hgd := hcd.2.1.differentiable one_ne_zero (0 : EuclideanSpace ℝ (Fin 1))
      have hhd := hcd.2.2.differentiable one_ne_zero (0 : EuclideanSpace ℝ (Fin 1))
      rw [(linNLP1 10).gradient_lagrangian 0 0 hfd hgd hhd, map_zero, map_zero, add_zero, add_zero,
        (linNLP1_norm_deriv_bounds 10 0).1] at hgrad
      norm_num at hgrad
    · rintro ⟨-, hmax⟩
      have hnorm_g :
          ‖WithLp.ofLp (coordMax 0 (maxWitnessAlg.prob.g (maxWitnessAlg.x k)))‖ = 0 := by
        have h1 : coordMax 0 (maxWitnessAlg.prob.g (maxWitnessAlg.x k)) = 0 := by
          ext i; simp [maxWitnessAlg, linNLP1]
        rw [h1]; simp
      have hnorm_h : ‖WithLp.ofLp (maxWitnessAlg.prob.h (maxWitnessAlg.x k))‖ = 0 := by
        have h1 : maxWitnessAlg.prob.h (maxWitnessAlg.x k) = 0 := by
          ext i; simp [maxWitnessAlg, maxWitnessX, hk_lt, linNLP1]
        rw [h1]; simp
      rw [hnorm_g, hnorm_h, max_self] at hmax
      norm_num at hmax
  · have hx100 : maxWitnessX 100 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-10 : ℝ)) := by
      simp [maxWitnessX, maxWitnessUps]
    dsimp only [maxWitnessAlg]
    rw [hx100]
    exact linNLP1_not_stop_of_gt 10 (-10) 1 (1 / 2) 1 (maxWitnessAlg.mu 100)
      (maxWitnessAlg.lam 100) (by norm_num) (by norm_num)

end Erratum2

/-! ### 5. Note 3: Ceiling Outside Product in Eq. (4.2) and Theorem 4.2 -/

section Erratum3

private noncomputable def ceilWitnessAlg : ElasticALM 1 1 1 :=
  { prob := linNLP1 1
    upsilon0 := 1
    safeG := boxSet (WithLp.toLp 2 (fun _ ↦ 0)) (WithLp.toLp 2 (fun _ ↦ 1))
    safeH := boxSet (WithLp.toLp 2 (fun _ ↦ -1)) (WithLp.toLp 2 (fun _ ↦ 1))
    tau := 1 / 10000
    gamma := 1 / 2
    eta := 3 / 5
    x := fun k ↦ WithLp.toLp 2 (fun _ ↦ -(if k = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (k - 1)))
    muHat := fun _ ↦ 0
    lamHat := fun _ ↦ 0
    upsilon := fun k ↦ if k = 0 then 1 else (1 / 2 : ℝ) ^ (k - 1)
    rho := fun k ↦ if k = 0 then 1 else (6 / 5 : ℝ) ^ (k - 1) }

private lemma ceilWitnessAlg_isElasticALM : ceilWitnessAlg.IsElasticALM := by
  have hres : ∀ k, ceilWitnessAlg.residual k = ceilWitnessAlg.upsilon k := fun k ↦ by
    rw [linNLP1_residual_eq ceilWitnessAlg 1 rfl (fun _ ↦ rfl) k]
    have hup : 0 < ceilWitnessAlg.upsilon k := by
      dsimp only [ceilWitnessAlg]; split_ifs <;> positivity
    dsimp only [ceilWitnessAlg] at hup ⊢
    rw [linNLP1_norm_h_val, abs_neg, abs_of_pos hup]
  dsimp only [ceilWitnessAlg]
  refine ⟨one_pos, ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, isCompact_boxSet_fin1 0 1,
    ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩, isCompact_boxSet_fin1 (-1) 1,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩,
    rfl, rfl, fun k ↦ ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, smul_zero _⟩,
      ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩, smul_zero _⟩⟩, fun k ↦ ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · have hnot : ¬ (ceilWitnessAlg.residual k ≤
          (1 / 10000 : ℝ) * ceilWitnessAlg.residual (k - 1)) := by
        rw [hres k, hres (k - 1)]
        dsimp only [ceilWitnessAlg]
        rcases eq_or_ne k 1 with rfl | hk1
        · norm_num
        · have hk1' : k - 1 ≠ 0 := by omega
          rw [ite_eq_right hk0, ite_eq_right hk1',
            show k - 1 - 1 = k - 2 by omega, show k - 1 = (k - 2) + 1 by omega, pow_succ']
          linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k - 2)]
      change (if k = 0 ∨ ceilWitnessAlg.residual k ≤
          (1 / 10000 : ℝ) * ceilWitnessAlg.residual (k - 1) then _ else _)
      rw [ite_eq_right (not_or.2 ⟨hk0, hnot⟩)]
      dsimp only [ceilWitnessAlg]
      rcases eq_or_ne k 1 with rfl | hk1
      · norm_num
      · simp only [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right hk0]
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ', pow_succ']
        constructor <;> ring

private lemma ceilWitnessAlg_props :
    setExtent ceilWitnessAlg.safeG = 1 ∧ setExtent ceilWitnessAlg.safeH = 1 ∧
    (∀ k, 0 < ceilWitnessAlg.upsilon k ∧ ceilWitnessAlg.upsilon k ≤ 1) ∧
    (∀ k, ceilWitnessAlg.residual k ≤ 1) ∧
    outerIterBoundOrig ceilWitnessAlg 0 1 1 1 1 (2 / 5) (1 / 10) = 1 ∧
    (∀ k ≤ 2, ¬ ceilWitnessAlg.prob.IsApproxKKTTol (ceilWitnessAlg.x k) (ceilWitnessAlg.mu k)
        (ceilWitnessAlg.lam k) (1 / 10) (2 / 5) ∧
      ¬ ceilWitnessAlg.prob.IsApproxFeasStatTol (ceilWitnessAlg.x k) (2 / 5) (1 / 10)) := by
  have hextG : setExtent ceilWitnessAlg.safeG = 1 := by
    dsimp only [ceilWitnessAlg]; rw [setExtent_Icc_fin1 zero_le_one]; norm_num
  have hextH : setExtent ceilWitnessAlg.safeH = 1 := by
    dsimp only [ceilWitnessAlg]; rw [setExtent_Icc_fin1 (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num
  have hups : ∀ k, 0 < ceilWitnessAlg.upsilon k ∧ ceilWitnessAlg.upsilon k ≤ 1 := fun k ↦ by
    dsimp only [ceilWitnessAlg]
    split_ifs
    · exact ⟨one_pos, le_rfl⟩
    · exact ⟨pow_pos (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hres : ∀ k, ceilWitnessAlg.residual k ≤ 1 := fun k ↦ by
    rw [linNLP1_residual_eq ceilWitnessAlg 1 rfl (fun _ ↦ rfl) k]
    have hx_eq : ceilWitnessAlg.prob.h (ceilWitnessAlg.x k) =
        (linNLP1 1).h (WithLp.toLp 2 (fun _ ↦ -(ceilWitnessAlg.upsilon k))) := rfl
    rw [hx_eq, linNLP1_norm_h_val, abs_neg, abs_of_pos (hups k).1]
    exact (hups k).2
  have hNout_orig : outerIterBoundOrig ceilWitnessAlg 0 1 1 1 1 (2 / 5) (1 / 10) = 1 := by
    rw [outerIterBoundOrig_def]
    have hupd_eq : penUpdatesBoundOrig ceilWitnessAlg 1 1 1 (2 / 5) (1 / 10) = 8 := by
      rw [penUpdatesBoundOrig_def, hextG, hextH]
      have hrho0 : ceilWitnessAlg.rho 0 = 1 := rfl
      rw [hrho0]
      dsimp only [ceilWitnessAlg]
      have ht1 : Nat.ceil (Real.log ((1 / 10 : ℝ) / (2 * (1 * 1 + 1 * 1))) /
          Real.log (3 / 5)) = 8 := by
        refine le_antisymm ?_ ?_
        · exact ceil_log_div_le_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · refine Nat.lt_ceil.2 ?_
          have hlog : Real.log (3 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
          have hmul : Real.log ((1 / 10 : ℝ) / (2 * (1 * 1 + 1 * 1))) <
              ((7 : ℕ) : ℝ) * Real.log (3 / 5) := by
            rw [← Real.log_pow, Real.log_lt_log_iff (by norm_num) (by norm_num)]
            norm_num
          exact (lt_div_iff_of_neg hlog).2 hmul
      have ht2 : Nat.ceil (Real.log (min 1 ((1 / 10 : ℝ) / (4 * 1)) / 1) /
          Real.log (1 / 2)) ≤ 8 :=
        ceil_log_div_le_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have ht3 : Nat.ceil (Real.log ((2 / 5 : ℝ) / (1 * 1 * 1)) / Real.log (3 / 5)) ≤ 8 :=
        ceil_log_div_le_of_pow_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      omega
    rw [hupd_eq]
    have hdiv := ceil_log_div_pos_lt_one (a := (1 / 10000 : ℝ)) (b := (2 / 5 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hlog8 : 0 < (Real.log ((2 / 5 : ℝ) / 1) / Real.log ceilWitnessAlg.tau) * (8 : ℝ) ∧
        (Real.log ((2 / 5 : ℝ) / 1) / Real.log ceilWitnessAlg.tau) * (8 : ℝ) < 1 := by
      have hlog : Real.log (1 / 10000 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hlt8 : Real.log (1 / 10000 : ℝ) < (8 : ℝ) * Real.log (2 / 5) := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
          Real.log_lt_log_iff (by norm_num) (by norm_num)]
        norm_num
      have hmul_lt : Real.log (2 / 5 : ℝ) / Real.log (1 / 10000) * 8 < 1 := by
        have h1 : (8 : ℝ) * Real.log (2 / 5) / Real.log (1 / 10000) < 1 :=
          (div_lt_one_of_neg hlog).2 hlt8
        rwa [mul_comm (8 : ℝ), ← div_mul_eq_mul_div] at h1
      dsimp only [ceilWitnessAlg]
      exact ⟨mul_pos (by simpa using hdiv.1) (by norm_num), by simpa using hmul_lt⟩
    rw [Nat.cast_zero, Nat.cast_ofNat, max_eq_right hlog8.1.le]
    exact (Nat.ceil_eq_iff one_ne_zero).2 ⟨by simpa using hlog8.1, by simpa using hlog8.2.le⟩
  refine ⟨hextG, hextH, hups, hres, hNout_orig, fun k hk ↦ ?_⟩
  have hval : 2 / 5 < ceilWitnessAlg.upsilon k := by
    interval_cases k <;> norm_num [ceilWitnessAlg]
  change ¬ (linNLP1 1).IsApproxKKTTol (WithLp.toLp 2 (fun _ ↦ -(ceilWitnessAlg.upsilon k)))
      (ceilWitnessAlg.mu k) (ceilWitnessAlg.lam k) (1 / 10) (2 / 5) ∧
    ¬ (linNLP1 1).IsApproxFeasStatTol (WithLp.toLp 2 (fun _ ↦ -(ceilWitnessAlg.upsilon k)))
      (2 / 5) (1 / 10)
  exact linNLP1_not_stop_of_gt 1 (-(ceilWitnessAlg.upsilon k)) (2 / 5) (1 / 10) (1 / 10)
    (ceilWitnessAlg.mu k) (ceilWitnessAlg.lam k)
    (by simpa [abs_of_pos (hups k).1] using hval)
    (by simpa [abs_of_pos (hups k).1] using lt_trans (by norm_num) hval)

/-- Counterexample showing that placing `⌈·⌉` outside `(log(δ/c_viol)/log τ) N_upd` fails:
on a genuine `ElasticALM 1 1 1` instance (`K = 0`, `ε_k = 0`, `δ_low ∈ (0, δ]`, `C^1` data,
`c_D > 0`, `extent(safeG) > 0`), `outerIterBoundOrig = 1`, yet neither stopping condition holds
for any `k ≤ 1`. -/
theorem complexity_outer_ceil_counterexample :
    ∃ (alg : ElasticALM 1 1 1) (K : ℕ) (eps : ℕ → ℝ)
      (epsilon delta deltaLow cf cg ch cviol : ℝ),
      alg.IsElasticALM ∧
      ContDiff ℝ 1 alg.prob.f ∧ ContDiff ℝ 1 alg.prob.g ∧ ContDiff ℝ 1 alg.prob.h ∧
      0 < epsilon ∧ 0 < delta ∧ deltaLow ∈ Set.Ioc 0 delta ∧
      0 < cf ∧ 0 < cg ∧ 0 < ch ∧ 0 < cviol ∧
      0 < setExtent alg.safeG ∧ 0 < cg * setExtent alg.safeG + ch * setExtent alg.safeH ∧
      Tendsto eps atTop (𝓝 0) ∧
      (∀ k ≥ K, eps k ≤ min epsilon (deltaLow / 4)) ∧
      (∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
        (eps k) (alg.x k)) ∧
      (∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ cf) ∧
      (∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ cg) ∧
      (∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ ch) ∧
      (∀ k, alg.residual k ≤ cviol) ∧
      outerIterBoundOrig alg K cf cg ch cviol delta deltaLow = 1 ∧
      ∀ k ≤ outerIterBoundOrig alg K cf cg ch cviol delta deltaLow,
        ¬ alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta ∧
        ¬ alg.prob.IsApproxFeasStatTol (alg.x k) delta deltaLow := by
  have hcd := linNLP1_contDiff 1
  have hp := ceilWitnessAlg_props
  refine ⟨ceilWitnessAlg, 0, fun _ ↦ 0, 1 / 10, 2 / 5, 1 / 10, 1, 1, 1, 1,
    ceilWitnessAlg_isElasticALM, hcd.1, hcd.2.1, hcd.2.2, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, one_pos, one_pos, one_pos, one_pos,
    by rw [hp.1]; exact one_pos, by rw [hp.1, hp.2.1]; norm_num,
    tendsto_const_nhds, fun _ _ ↦ by norm_num, fun k ↦ ?_,
    fun k ↦ by
      dsimp only [ceilWitnessAlg]
      rw [(linNLP1_norm_deriv_bounds 1 _).1]; norm_num,
    fun k ↦ by
      dsimp only [ceilWitnessAlg]
      rw [(linNLP1_norm_deriv_bounds 1 _).2.1]; norm_num,
    fun k ↦ (linNLP1_norm_deriv_bounds 1 (ceilWitnessAlg.x k)).2.2,
    hp.2.2.2.1, hp.2.2.2.2.1, fun k hk ↦ ?_⟩
  · have hups_k := (hp.2.2.1 k).1
    have hst := linNLP1_isApproxStationary 1 (ceilWitnessAlg.upsilon k) 0 hups_k 0 le_rfl
    have hlam0 : WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext i; simp
    have hx_eq : WithLp.toLp 2 (fun _ : Fin 1 ↦ -(ceilWitnessAlg.upsilon k * (1 + 0))) =
        ceilWitnessAlg.x k := by
      ext i; simp [ceilWitnessAlg]
    rw [← hx_eq]
    rw [hlam0] at hst
    exact hst
  · have hno := hp.2.2.2.2.2 k (by rw [hp.2.2.2.2.1] at hk; omega)
    exact ⟨fun hkk ↦ hno.1 (by
      refine ⟨hkk.1, hkk.2.1.trans (by norm_num), hkk.2.2.1, hkk.2.2.2.1, hkk.2.2.2.2⟩),
      hno.2⟩

/-- Counterexample showing that the outer ceiling placement causes `totalIterBoundOrig` to fail:
with `ε_k = max{min{ε, δ_low/4}, γ_ε^k ε₀}`, `K = 0`, `outerIterBoundOrig = 1`, and
`totalIterBoundOrig = 27200`, the earliest stopping iterate satisfies `1 < k` and cumulative
inner iterations strictly exceed `27200`. -/
theorem total_count_iterations_ceil_counterexample :
    ∃ (alg : ElasticALM 1 1 1) (eps : ℕ → ℝ) (innerSteps : ℕ → ℕ)
      (epsilon delta deltaLow cf cg ch cviol cin eps0 gammaEps : ℝ),
      alg.IsElasticALM ∧
      ContDiff ℝ 1 alg.prob.f ∧ ContDiff ℝ 1 alg.prob.g ∧ ContDiff ℝ 1 alg.prob.h ∧
      0 < epsilon ∧ 0 < delta ∧ deltaLow ∈ Set.Ioc 0 delta ∧
      0 < cf ∧ 0 < cg ∧ 0 < ch ∧ 0 < cviol ∧ 0 < cin ∧
      0 < eps0 ∧ gammaEps ∈ Set.Ioo 0 1 ∧
      0 < setExtent alg.safeG ∧ 0 < cg * setExtent alg.safeG + ch * setExtent alg.safeH ∧
      (∀ k, eps k = max (min epsilon (deltaLow / 4)) (gammaEps ^ k * eps0)) ∧
      (∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
        (eps k) (alg.x k)) ∧
      (∀ k, (innerSteps k : ℝ) ≤ innerIterBound cin (alg.upsilon k) (eps k)) ∧
      (∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ cf) ∧
      (∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ cg) ∧
      (∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ ch) ∧
      (∀ k, alg.residual k ≤ cviol) ∧
      let K := innerTolIndex eps0 gammaEps epsilon deltaLow
      outerIterBoundOrig alg K cf cg ch cviol delta deltaLow = 1 ∧
      totalIterBoundOrig alg K cf cg ch cviol delta deltaLow cin eps0 gammaEps = 27200 ∧
      ∀ k, (alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta ∨
          alg.prob.IsApproxFeasStatTol (alg.x k) delta deltaLow) →
        outerIterBoundOrig alg K cf cg ch cviol delta deltaLow < k ∧
        totalIterBoundOrig alg K cf cg ch cviol delta deltaLow cin eps0 gammaEps <
          ∑ j ∈ Finset.range (k + 1), innerSteps j := by
  let eps : ℕ → ℝ := fun k ↦ max (min (1 / 10 : ℝ) ((1 / 10 : ℝ) / 4))
    ((1 / 2 : ℝ) ^ k * (1 / 40))
  let innerSteps : ℕ → ℕ := fun k ↦ if k = 0 then 1600 else 1600 * 4 ^ (k - 1)
  have heps_eq : ∀ k, eps k = (1 / 40 : ℝ) := fun k ↦ by
    dsimp only [eps]
    have hmin : min (1 / 10 : ℝ) ((1 / 10 : ℝ) / 4) = 1 / 40 := by norm_num
    rw [hmin]
    exact max_eq_left (mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  have hcd := linNLP1_contDiff 1
  have hp := ceilWitnessAlg_props
  have hK0 : innerTolIndex (1 / 40) (1 / 2) (1 / 10) (1 / 10) = 0 := by
    rw [innerTolIndex_def]
    norm_num
  have hNtot : totalIterBoundOrig ceilWitnessAlg 0 1 1 1 1 (2 / 5) (1 / 10) 1 (1 / 40) (1 / 2) =
      27200 := by
    rw [totalIterBoundOrig_def, hp.2.2.2.2.1]
    have hval : (1 / (ceilWitnessAlg.upsilon0 * (1 / 40 : ℝ)) ^ 2) *
        ((((ceilWitnessAlg.gamma * (1 / 2))⁻¹ ^ 2) ^ (1 + 1) - 1) /
          (((ceilWitnessAlg.gamma * (1 / 2))⁻¹ ^ 2) - 1)) = (27200 : ℝ) := by
      dsimp only [ceilWitnessAlg]
      norm_num
    rw [hval]
    exact Nat.ceil_natCast 27200
  refine ⟨ceilWitnessAlg, eps, innerSteps, 1 / 10, 2 / 5, 1 / 10, 1, 1, 1, 1, 1, 1 / 40, 1 / 2,
    ceilWitnessAlg_isElasticALM, hcd.1, hcd.2.1, hcd.2.2, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, one_pos, one_pos, one_pos, one_pos, one_pos, by norm_num,
    ⟨by norm_num, by norm_num⟩, by rw [hp.1]; exact one_pos, by rw [hp.1, hp.2.1]; norm_num,
    fun _ ↦ rfl, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ by
      dsimp only [ceilWitnessAlg]
      rw [(linNLP1_norm_deriv_bounds 1 _).1]; norm_num,
    fun k ↦ by
      dsimp only [ceilWitnessAlg]
      rw [(linNLP1_norm_deriv_bounds 1 _).2.1]; norm_num,
    fun k ↦ (linNLP1_norm_deriv_bounds 1 (ceilWitnessAlg.x k)).2.2,
    hp.2.2.2.1, ?_, ?_, fun k hk_stop ↦ ?_⟩
  · have hups_k := (hp.2.2.1 k).1
    have hst := linNLP1_isApproxStationary 1 (ceilWitnessAlg.upsilon k) 0 hups_k (1 / 40)
      (by norm_num)
    have hlam0 : WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext i; simp
    have hx_eq : WithLp.toLp 2 (fun _ : Fin 1 ↦ -(ceilWitnessAlg.upsilon k * (1 + 0))) =
        ceilWitnessAlg.x k := by
      ext i; simp [ceilWitnessAlg]
    rw [heps_eq k, ← hx_eq]
    rw [hlam0] at hst
    exact hst
  · rw [innerIterBound_def, heps_eq k]
    dsimp only [innerSteps, ceilWitnessAlg]
    split_ifs
    · norm_num
    · push_cast
      rw [show (4 : ℝ) ^ (k - 1) = (2 ^ 2) ^ (k - 1) by norm_num, ← pow_mul, mul_comm 2,
        pow_mul]
      have hpow : 1 / ((1 / 2 : ℝ) ^ (k - 1) * (1 / 40)) ^ 2 =
          (1600 : ℝ) * (2 ^ (k - 1)) ^ 2 := by
        field_simp
        rw [← pow_mul, ← pow_mul, mul_right_comm _ (1600 : ℝ), ← mul_pow]
        norm_num
      rw [hpow]
  · rw [hK0]; exact hp.2.2.2.2.1
  · rw [hK0]; exact hNtot
  · rw [hK0, hp.2.2.2.2.1, hNtot]
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hno := hp.2.2.2.2.2 k (by omega)
      rcases hk_stop with hk1 | hk2
      · exact hno.1 hk1
      · exact hno.2 hk2
    refine ⟨by omega, ?_⟩
    have hsub_rng : Finset.range 4 ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    have hsum4 : ∑ j ∈ Finset.range 4, innerSteps j = 35200 := by
      norm_num [Finset.sum_range_succ, innerSteps]
    have hle_sum := Finset.sum_le_sum_of_subset hsub_rng (f := innerSteps)
    omega

end Erratum3

/-! ### 6. Note 4: Missing `υ₀ ϱ₀` in Term 1 -/

section Erratum4

/-- Counterexample showing that omitting `υ₀ ϱ₀` from the first logarithm denominator of
`penUpdatesBound` fails even after using `+` and moving the ceiling inside the product: for
`υ₀ = 10^4, ϱ₀ = 1`, `penUpdatesBoundOrig = 1`, `outerIterBoundOrig = 1`, and
`outerIterBoundHalfRepaired = 2`, yet neither stopping condition holds for any `k ≤ 2`. -/
theorem complexity_outer_term1_counterexample :
    ∃ (alg : ElasticALM 1 1 1) (K : ℕ) (eps : ℕ → ℝ)
      (epsilon delta deltaLow cf cg ch cviol : ℝ),
      alg.IsElasticALM ∧
      ContDiff ℝ 1 alg.prob.f ∧ ContDiff ℝ 1 alg.prob.g ∧ ContDiff ℝ 1 alg.prob.h ∧
      0 < epsilon ∧ 0 < delta ∧ deltaLow ∈ Set.Ioc 0 delta ∧
      0 < cf ∧ 0 < cg ∧ 0 < ch ∧ 0 < cviol ∧
      0 < setExtent alg.safeG ∧ 0 < cg * setExtent alg.safeG + ch * setExtent alg.safeH ∧
      Tendsto eps atTop (𝓝 0) ∧
      (∀ k ≥ K, eps k ≤ min epsilon (deltaLow / 4)) ∧
      (∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
        (eps k) (alg.x k)) ∧
      (∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ cf) ∧
      (∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ cg) ∧
      (∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ ch) ∧
      (∀ k, alg.residual k ≤ cviol) ∧
      penUpdatesBoundOrig alg cf cg ch delta deltaLow = 1 ∧
      outerIterBoundOrig alg K cf cg ch cviol delta deltaLow = 1 ∧
      outerIterBoundHalfRepaired alg K cf cg ch cviol delta deltaLow = 2 ∧
      ∀ k ≤ outerIterBoundHalfRepaired alg K cf cg ch cviol delta deltaLow,
        ¬ alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta ∧
        ¬ alg.prob.IsApproxFeasStatTol (alg.x k) delta deltaLow := by
  let safeG : Set (EuclideanSpace ℝ (Fin 1)) :=
    boxSet (WithLp.toLp 2 (fun _ ↦ 0)) (WithLp.toLp 2 (fun _ ↦ 1 / 100000))
  let safeH : Set (EuclideanSpace ℝ (Fin 1)) :=
    boxSet (WithLp.toLp 2 (fun _ ↦ -1)) (WithLp.toLp 2 (fun _ ↦ 1))
  let upsSeq : ℕ → ℝ := fun k ↦ if k = 0 then 10000 else (1 / 100000 : ℝ) ^ (k - 1) * 10000
  let rhoSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (100 : ℝ) ^ (k - 1)
  let alg : ElasticALM 1 1 1 :=
    { prob := linNLP1 0
      upsilon0 := 10000
      safeG := safeG
      safeH := safeH
      tau := 1 / 100000
      gamma := 1 / 100000
      eta := 1 / 1000
      x := fun k ↦ WithLp.toLp 2 (fun _ ↦ -(upsSeq k * rhoSeq k))
      muHat := fun _ ↦ 0
      lamHat := fun k ↦ WithLp.toLp 2 (fun _ ↦ rhoSeq k)
      upsilon := upsSeq
      rho := rhoSeq }
  have hups_pos : ∀ k, 0 < upsSeq k := fun k ↦ by
    dsimp only [upsSeq]; split_ifs <;> positivity
  have hrho_pos : ∀ k, 0 < rhoSeq k := fun k ↦ by
    dsimp only [rhoSeq]; split_ifs <;> positivity
  have hur_eq : ∀ k, upsSeq k * rhoSeq k =
      if k = 0 then 10000 else (1 / 1000 : ℝ) ^ (k - 1) * 10000 := fun k ↦ by
    dsimp only [upsSeq, rhoSeq]
    split_ifs
    · norm_num
    · rw [mul_assoc, mul_comm 10000, ← mul_assoc, ← mul_pow]
      norm_num
  have hres_eq : ∀ k, alg.residual k = upsSeq k * rhoSeq k := fun k ↦ by
    rw [linNLP1_residual_eq alg 0 rfl (fun _ ↦ rfl) k]
    dsimp only [alg]
    rw [linNLP1_norm_h_val, abs_neg, abs_of_pos (mul_pos (hups_pos k) (hrho_pos k))]
  have hAlg : alg.IsElasticALM := by
    refine ⟨by norm_num, ⟨0, fun _ ↦ ⟨le_rfl, by norm_num⟩⟩, isCompact_boxSet_fin1 0 (1 / 100000),
      ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩, isCompact_boxSet_fin1 (-1) 1,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩,
      rfl, rfl, fun k ↦ ⟨⟨0, fun _ ↦ ⟨le_rfl, by norm_num⟩, smul_zero _⟩,
        ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ ⟨by norm_num, le_rfl⟩, ?_⟩⟩, fun k ↦ ?_⟩
    · dsimp only [alg]
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    · ext i; simp [alg]
    · by_cases hk0 : k = 0
      · subst hk0; simp [alg, upsSeq, rhoSeq]
      · have hnot : ¬ (alg.residual k ≤ alg.tau * alg.residual (k - 1)) := by
          rw [hres_eq k, hres_eq (k - 1), hur_eq k, hur_eq (k - 1)]
          dsimp only [alg]
          rcases eq_or_ne k 1 with rfl | hk1
          · norm_num
          · have hk1' : k - 1 ≠ 0 := by omega
            rw [ite_eq_right hk0, ite_eq_right hk1',
              show k - 1 - 1 = k - 2 by omega, show k - 1 = (k - 2) + 1 by omega, pow_succ']
            linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 1000) (k - 2)]
        rw [ite_eq_right (not_or.2 ⟨hk0, hnot⟩)]
        dsimp only [alg, upsSeq, rhoSeq]
        rcases eq_or_ne k 1 with rfl | hk1
        · norm_num
        · simp only [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right hk0]
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ', pow_succ']
          constructor <;> ring
  have hcd := linNLP1_contDiff 0
  have hextG : setExtent safeG = 1 / 100000 := by
    rw [setExtent_Icc_fin1 (by norm_num : (0 : ℝ) ≤ 1 / 100000)]; norm_num
  have hextH : setExtent safeH = 1 := by
    rw [setExtent_Icc_fin1 (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num
  have hNupd_orig : penUpdatesBoundOrig alg (1 / 4) 1 1 4 3 = 1 := by
    rw [penUpdatesBoundOrig_def]
    dsimp only [alg]
    rw [hextG, hextH, show rhoSeq 0 = 1 from rfl]
    have ht1 : Nat.ceil (Real.log (3 / (2 * (1 * (1 / 100000) + 1 * 1))) /
        Real.log (1 / 1000)) = 0 :=
      ceil_log_div_eq_zero_of_one_le (by norm_num) (by norm_num) (by norm_num)
    have ht2_div := ceil_log_div_pos_lt_one (a := (1 / 100000 : ℝ))
      (b := min 1 ((3 : ℝ) / (4 * (1 / 4))) / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ht2 : Nat.ceil (Real.log (min 1 ((3 : ℝ) / (4 * (1 / 4))) / 10000) /
        Real.log (1 / 100000)) = 1 :=
      (Nat.ceil_eq_iff one_ne_zero).2 ⟨by simpa using ht2_div.1, by simpa using ht2_div.2.le⟩
    have ht3 : Nat.ceil (Real.log (4 / ((1 / 100000) * 10000 * 1)) /
        Real.log (1 / 1000)) = 0 :=
      ceil_log_div_eq_zero_of_one_le (by norm_num) (by norm_num) (by norm_num)
    rw [ht1, ht2, ht3]
    norm_num
  have hdiv := ceil_log_div_pos_lt_one (a := (1 / 100000 : ℝ)) (b := (4 / 10000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hceil1 : Nat.ceil (Real.log ((4 : ℝ) / 10000) / Real.log alg.tau) = 1 := by
    dsimp only [alg]
    exact (Nat.ceil_eq_iff one_ne_zero).2 ⟨by simpa using hdiv.1, by simpa using hdiv.2.le⟩
  have hNout_orig : outerIterBoundOrig alg 0 (1 / 4) 1 1 10000 4 3 = 1 := by
    rw [outerIterBoundOrig_def, hNupd_orig, Nat.cast_one, mul_one,
      Nat.cast_zero, max_eq_right hdiv.1.le]
    exact hceil1
  have hNout_half : outerIterBoundHalfRepaired alg 0 (1 / 4) 1 1 10000 4 3 = 2 := by
    rw [outerIterBoundHalfRepaired_def, hNupd_orig, hceil1]
    norm_num
  refine ⟨alg, 0, fun _ ↦ 0, 1, 4, 3, 1 / 4, 1, 1, 10000,
    hAlg, hcd.1, hcd.2.1, hcd.2.2, one_pos, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, one_pos, one_pos, by norm_num,
    by rw [hextG]; norm_num, by rw [hextG, hextH]; norm_num,
    tendsto_const_nhds, fun _ _ ↦ by norm_num, fun k ↦ ?_,
    fun k ↦ by rw [(linNLP1_norm_deriv_bounds 0 (alg.x k)).1]; norm_num,
    fun k ↦ by rw [(linNLP1_norm_deriv_bounds 0 (alg.x k)).2.1]; norm_num,
    fun k ↦ (linNLP1_norm_deriv_bounds 0 (alg.x k)).2.2,
    fun k ↦ ?_, hNupd_orig, hNout_orig, hNout_half, fun k hk ↦ ?_⟩
  · have hups_k := hups_pos k
    have hx_eq : WithLp.toLp 2 (fun _ : Fin 1 ↦ -(upsSeq k * rhoSeq k)) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ -(upsSeq k * (0 + rhoSeq k))) := by
      ext i; simp
    change (linNLP1 0).IsApproxStationary (upsSeq k) 0 (WithLp.toLp 2 (fun _ ↦ rhoSeq k)) 0
      (WithLp.toLp 2 (fun _ ↦ -(upsSeq k * rhoSeq k)))
    rw [hx_eq]
    exact linNLP1_isApproxStationary 0 (upsSeq k) (rhoSeq k) hups_k 0 le_rfl
  · rw [hres_eq k, hur_eq k]
    split_ifs
    · exact le_rfl
    · exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  · rw [hNout_half] at hk
    have hgt : 4 < upsSeq k * rhoSeq k := by
      rw [hur_eq k]
      interval_cases k <;> norm_num
    change ¬ (linNLP1 0).IsApproxKKTTol (WithLp.toLp 2 (fun _ ↦ -(upsSeq k * rhoSeq k)))
        (alg.mu k) (alg.lam k) 1 4 ∧
      ¬ (linNLP1 0).IsApproxFeasStatTol (WithLp.toLp 2 (fun _ ↦ -(upsSeq k * rhoSeq k))) 4 3
    exact linNLP1_not_stop_of_gt 0 (-(upsSeq k * rhoSeq k)) 4 3 1 (alg.mu k) (alg.lam k)
      (by simpa [abs_of_pos (mul_pos (hups_pos k) (hrho_pos k))] using hgt)
      (by simpa [abs_of_pos (mul_pos (hups_pos k) (hrho_pos k))] using lt_trans (by norm_num) hgt)

end Erratum4

/-! ### 7. Note 5: `K = 0` Offset in Eq. (4.2) (`K` vs `max K 1`) -/

section Erratum5

/-- Counterexample showing that replacing `max K 1` with bare `K` fails when `K = 0`: even with
`+`, inner ceiling, and `υ₀ ϱ₀` restored in `penUpdatesBound`, when `K = 0`,
`penUpdatesBound = 1`, and `δ < c_viol`, the initial condition `V_{-1} = +∞` forces
`υ₁ = υ₀`, so `outerIterBoundZeroK = 1` while neither stopping condition holds for `k ≤ 1`. -/
theorem complexity_outer_zero_K_counterexample :
    ∃ (alg : ElasticALM 1 1 1) (K : ℕ) (eps : ℕ → ℝ)
      (epsilon delta deltaLow cf cg ch cviol : ℝ),
      alg.IsElasticALM ∧
      ContDiff ℝ 1 alg.prob.f ∧ ContDiff ℝ 1 alg.prob.g ∧ ContDiff ℝ 1 alg.prob.h ∧
      0 < epsilon ∧ 0 < delta ∧ deltaLow ∈ Set.Ioc 0 delta ∧
      0 < cf ∧ 0 < cg ∧ 0 < ch ∧ 0 < cviol ∧
      0 < setExtent alg.safeG ∧ 0 < cg * setExtent alg.safeG + ch * setExtent alg.safeH ∧
      Tendsto eps atTop (𝓝 0) ∧
      (∀ k ≥ K, eps k ≤ min epsilon (deltaLow / 4)) ∧
      (∀ k, alg.prob.IsApproxStationary (alg.upsilon k) (alg.muHat k) (alg.lamHat k)
        (eps k) (alg.x k)) ∧
      (∀ k, ‖gradient alg.prob.f (alg.x k)‖ ≤ cf) ∧
      (∀ k, ‖fderiv ℝ alg.prob.g (alg.x k)‖ ≤ cg) ∧
      (∀ k, ‖fderiv ℝ alg.prob.h (alg.x k)‖ ≤ ch) ∧
      (∀ k, alg.residual k ≤ cviol) ∧
      penUpdatesBound alg cf cg ch delta deltaLow = 1 ∧
      outerIterBoundZeroK alg K cf cg ch cviol delta deltaLow = 1 ∧
      ∀ k ≤ outerIterBoundZeroK alg K cf cg ch cviol delta deltaLow,
        ¬ alg.prob.IsApproxKKTTol (alg.x k) (alg.mu k) (alg.lam k) epsilon delta ∧
        ¬ alg.prob.IsApproxFeasStatTol (alg.x k) delta deltaLow := by
  let safeG : Set (EuclideanSpace ℝ (Fin 1)) :=
    boxSet (WithLp.toLp 2 (fun _ ↦ 0)) (WithLp.toLp 2 (fun _ ↦ 1 / 10))
  let safeH : Set (EuclideanSpace ℝ (Fin 1)) :=
    boxSet (WithLp.toLp 2 (fun _ ↦ -1 / 10)) (WithLp.toLp 2 (fun _ ↦ 1 / 10))
  let upsSeq : ℕ → ℝ := fun k ↦ if k = 0 then 8 else (1 / 10 : ℝ) ^ (k - 1) * 8
  let rhoSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (2 : ℝ) ^ (k - 1)
  let alg : ElasticALM 1 1 1 :=
    { prob := linNLP1 (1 / 4)
      upsilon0 := 8
      safeG := safeG
      safeH := safeH
      tau := 1 / 20
      gamma := 1 / 10
      eta := 1 / 5
      x := fun k ↦ WithLp.toLp 2 (fun _ ↦ -((1 / 4 : ℝ) * upsSeq k))
      muHat := fun _ ↦ 0
      lamHat := fun _ ↦ 0
      upsilon := upsSeq
      rho := rhoSeq }
  have hups_pos : ∀ k, 0 < upsSeq k := fun k ↦ by
    dsimp only [upsSeq]; split_ifs <;> positivity
  have hres_eq : ∀ k, alg.residual k = (1 / 4 : ℝ) * upsSeq k := fun k ↦ by
    rw [linNLP1_residual_eq alg (1 / 4) rfl (fun _ ↦ rfl) k]
    dsimp only [alg]
    rw [linNLP1_norm_h_val, abs_neg, abs_of_pos (mul_pos (by norm_num) (hups_pos k))]
  have hAlg : alg.IsElasticALM := by
    refine ⟨by norm_num, ⟨0, fun _ ↦ ⟨le_rfl, by norm_num⟩⟩, isCompact_boxSet_fin1 0 (1 / 10),
      ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩, isCompact_boxSet_fin1 (-1 / 10) (1 / 10),
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩,
      rfl, rfl, fun k ↦ ⟨⟨0, fun _ ↦ ⟨le_rfl, by norm_num⟩, smul_zero _⟩,
        ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩, smul_zero _⟩⟩, fun k ↦ ?_⟩
    · dsimp only [alg]; rw [Real.lt_sqrt (by norm_num)]; norm_num
    · by_cases hk0 : k = 0
      · subst hk0; simp [alg, upsSeq, rhoSeq]
      · have hnot : ¬ (alg.residual k ≤ alg.tau * alg.residual (k - 1)) := by
          rw [hres_eq k, hres_eq (k - 1)]
          dsimp only [alg, upsSeq]
          rcases eq_or_ne k 1 with rfl | hk1
          · norm_num
          · have hk1' : k - 1 ≠ 0 := by omega
            rw [ite_eq_right hk0, ite_eq_right hk1',
              show k - 1 - 1 = k - 2 by omega, show k - 1 = (k - 2) + 1 by omega, pow_succ']
            linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 10) (k - 2)]
        rw [ite_eq_right (not_or.2 ⟨hk0, hnot⟩)]
        dsimp only [alg, upsSeq, rhoSeq]
        rcases eq_or_ne k 1 with rfl | hk1
        · norm_num
        · simp only [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right hk0]
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ', pow_succ']
          constructor <;> ring
  have hcd := linNLP1_contDiff (1 / 4)
  have hextG : setExtent safeG = 1 / 10 := by
    rw [setExtent_Icc_fin1 (by norm_num : (0 : ℝ) ≤ 1 / 10)]; norm_num
  have hextH : setExtent safeH = 1 / 10 := by
    rw [setExtent_Icc_fin1 (by norm_num : (-1 / 10 : ℝ) ≤ 1 / 10)]; norm_num
  have hNupd : penUpdatesBound alg (1 / 4) 1 1 1 1 = 1 := by
    rw [penUpdatesBound_def]
    dsimp only [alg]
    rw [hextG, hextH, show rhoSeq 0 = 1 from rfl]
    have ht1_div := ceil_log_div_pos_lt_one (a := (1 / 5 : ℝ))
      (b := (1 : ℝ) / (2 * (1 * (1 / 10) + 1 * (1 / 10)) * 8 * 1))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ht1 : Nat.ceil (Real.log ((1 : ℝ) / (2 * (1 * (1 / 10) + 1 * (1 / 10)) * 8 * 1)) /
        Real.log (1 / 5)) = 1 :=
      (Nat.ceil_eq_iff one_ne_zero).2 ⟨by simpa using ht1_div.1, by simpa using ht1_div.2.le⟩
    have ht2_div := ceil_log_div_pos_lt_one (a := (1 / 10 : ℝ))
      (b := min 1 ((1 : ℝ) / (4 * (1 / 4))) / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ht2 : Nat.ceil (Real.log (min 1 ((1 : ℝ) / (4 * (1 / 4))) / 8) /
        Real.log (1 / 10)) = 1 :=
      (Nat.ceil_eq_iff one_ne_zero).2 ⟨by simpa using ht2_div.1, by simpa using ht2_div.2.le⟩
    have ht3 : Nat.ceil (Real.log ((1 : ℝ) / ((1 / 10) * 8 * 1)) / Real.log (1 / 5)) = 0 :=
      ceil_log_div_eq_zero_of_one_le (by norm_num) (by norm_num) (by norm_num)
    rw [ht1, ht2, ht3]
    norm_num
  have hdiv := ceil_log_div_pos_lt_one (a := (1 / 20 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hNout0 : outerIterBoundZeroK alg 0 (1 / 4) 1 1 2 1 1 = 1 := by
    rw [outerIterBoundZeroK_def, hNupd, zero_add, one_mul]
    dsimp only [alg]
    exact (Nat.ceil_eq_iff one_ne_zero).2 ⟨by simpa using hdiv.1, by simpa using hdiv.2.le⟩
  refine ⟨alg, 0, fun _ ↦ 0, 1, 1, 1, 1 / 4, 1, 1, 2,
    hAlg, hcd.1, hcd.2.1, hcd.2.2, one_pos, one_pos, ⟨one_pos, le_rfl⟩,
    by norm_num, one_pos, one_pos, by norm_num,
    by rw [hextG]; norm_num, by rw [hextG, hextH]; norm_num,
    tendsto_const_nhds, fun _ _ ↦ by norm_num, fun k ↦ ?_,
    fun k ↦ by rw [(linNLP1_norm_deriv_bounds (1 / 4) (alg.x k)).1]; norm_num,
    fun k ↦ by rw [(linNLP1_norm_deriv_bounds (1 / 4) (alg.x k)).2.1]; norm_num,
    fun k ↦ (linNLP1_norm_deriv_bounds (1 / 4) (alg.x k)).2.2,
    fun k ↦ ?_, hNupd, hNout0, fun k hk ↦ ?_⟩
  · have hups_k := hups_pos k
    have hx_eq : WithLp.toLp 2 (fun _ : Fin 1 ↦ -((1 / 4 : ℝ) * upsSeq k)) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ -(upsSeq k * ((1 / 4 : ℝ) + 0))) := by
      ext i; simp; ring
    have hlam0 : WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext i; simp
    change (linNLP1 (1 / 4)).IsApproxStationary (upsSeq k) 0 0 0
      (WithLp.toLp 2 (fun _ ↦ -((1 / 4 : ℝ) * upsSeq k)))
    rw [hx_eq, ← hlam0]
    exact linNLP1_isApproxStationary (1 / 4) (upsSeq k) 0 hups_k 0 le_rfl
  · rw [hres_eq k]
    have hle8 : upsSeq k ≤ 8 := by
      dsimp only [upsSeq]; split_ifs
      · exact le_rfl
      · exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  · rw [hNout0] at hk
    have hups8 : upsSeq k = 8 := by interval_cases k <;> simp [upsSeq]
    change ¬ (linNLP1 (1 / 4)).IsApproxKKTTol
        (WithLp.toLp 2 (fun _ ↦ -((1 / 4 : ℝ) * upsSeq k))) (alg.mu k) (alg.lam k) 1 1 ∧
      ¬ (linNLP1 (1 / 4)).IsApproxFeasStatTol
        (WithLp.toLp 2 (fun _ ↦ -((1 / 4 : ℝ) * upsSeq k))) 1 1
    rw [hups8]
    exact linNLP1_not_stop_of_gt (1 / 4) (-((1 / 4 : ℝ) * 8)) 1 1 1 (alg.mu k) (alg.lam k)
      (by norm_num) (by norm_num)

end Erratum5

end Papers.arxiv_2607_02697
