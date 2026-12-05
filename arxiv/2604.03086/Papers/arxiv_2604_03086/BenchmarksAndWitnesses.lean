module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Mohan Rajkumar, Dibyasri Barman,
   Kumar Vikram Singh, Debdipta Goswami, "On Data-Driven Koopman Representations of Nonlinear
   Delay Differential Equations", arXiv:2604.03086 (v2), https://arxiv.org/abs/2604.03086v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03086.StateReconstruction

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section IV Benchmark DDEs, Shift Semiflow, and Joint Non-Vacuity Witnesses

Formalization of Section IV (`main.tex:1170–1200`) of `arXiv:2604.03086v2`, together with
joint intended-domain non-vacuity and Wendland-$C^2$ surrogate witnesses:

1. **Section IV DDE models and metrics (`main.tex:1170–1200`)**:
   * scalar Hill-type DDE (`\label{eq:hill}`, `main.tex:1174–1177`):
     `hillDDERhs`, `hillDDEDrift`, `hillDDERhs_bounds_and_zero`;
   * 2D tumor–immune DDE with exact v2 coefficients (`\label{eq:tum}`, `main.tex:1179–1193`):
     `tumorImmuneDDERhs`, `tumorImmuneDDEDrift`, `tumorImmuneDDERhs_zero`;
   * step-wise mean prediction error $\mu_{z_k}$ (`main.tex:1196`, $N_{\mathrm{test}} = 100$):
     `stepwiseMeanPredictionError`, `stepwiseMeanPredictionError_nonneg`.
2. **Joint intended-domain non-vacuity (`exists_joint_nonvacuous_dde_koopman_model`)**:
   verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
   megatheorems, simultaneously instantiating a genuine retarded shift semiflow
   (`IsDDESemiflow`) solving $\dot{x}(t) = 0$, `HasRegularFlowMap`, `HasValidLocalDesign` with
   full row rank $nM + 1 = 3$, `HasBoundedLipschitzKernelFeatures` on a non-constant outer-product
   RKHS, a non-constant history $\phi \in W$, and Theorem 1 + Proposition 1.
3. **Wendland-$C^2$ surrogate & reconstruction witness
   (`exists_wendlandKernel1_surrogate_and_reconstruction_witness`)**:
   two distinct centers $p = 2$ on `WendlandRKHS` with `HasValidLocalDesign`, full row rank
   $3$ at both centers, and simultaneous firing of `norm_surrogateResidualVec_wendlandKernel1_le`
   and `norm_exactDiscretizedStep_sub_predictedNextStateVec_wendlandKernel1_le`.

## Main declarations

* `Papers.arxiv_2604_03086.hillDDERhs`, `Papers.arxiv_2604_03086.hillDDEDrift`,
  `Papers.arxiv_2604_03086.hillDDERhs_bounds_and_zero`
* `Papers.arxiv_2604_03086.tumorImmuneDDERhs`,
  `Papers.arxiv_2604_03086.tumorImmuneDDEDrift`,
  `Papers.arxiv_2604_03086.tumorImmuneDDERhs_zero`
* `Papers.arxiv_2604_03086.stepwiseMeanPredictionError`,
  `Papers.arxiv_2604_03086.stepwiseMeanPredictionError_nonneg`
* `Papers.arxiv_2604_03086.exists_joint_nonvacuous_dde_koopman_model`,
  `Papers.arxiv_2604_03086.exists_wendlandKernel1_surrogate_and_reconstruction_witness`

## Source correspondence

* Section IV, Eq. (24) (`\label{eq:hill}`, `main.tex:1174–1177`): `hillDDERhs`, `hillDDEDrift`,
  `hillDDERhs_bounds_and_zero`.
* Section IV, Eq. (25) (`\label{eq:tum}`, `main.tex:1179–1193`): `tumorImmuneDDERhs`,
  `tumorImmuneDDEDrift`, `tumorImmuneDDERhs_zero`.
* Section IV, step-wise mean prediction error $\mu_{z_k}$ (`main.tex:1196`):
  `stepwiseMeanPredictionError`, `stepwiseMeanPredictionError_nonneg`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03086

open Set Function Filter ContinuousMap ContinuousLinearMap InnerProductSpace
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexOrder
open scoped Papers.arxiv_2604_03086

/-! ### 1. Section IV Benchmark DDE Models and Metrics (`main.tex:1170–1200`) -/

/-- Right-hand side of the scalar Hill-type DDE (`\label{eq:hill}`, `main.tex:1174–1177`,
$\tau_d = 1$): $\dot{x}(t) = \frac{1}{1 + x(t - \tau_d)^2} - x(t)$. -/
noncomputable def hillDDERhs (xCurr xDelayed : ℝ) : ℝ :=
  1 / (1 + xDelayed ^ 2) - xCurr

theorem hillDDERhs_def (xCurr xDelayed : ℝ) :
    hillDDERhs xCurr xDelayed = 1 / (1 + xDelayed ^ 2) - xCurr := by rfl

/-- Vector-field drift $f(\varphi) \in \mathbb{R}^1$ for the scalar Hill-type DDE
(`\label{eq:hill}`, `main.tex:1174–1177`). -/
noncomputable def hillDDEDrift (τd : ℝ) (hτ : 0 < τd) (φ : HistorySpace τd 1) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦
    hillDDERhs (φ ⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩ 0)
      (φ ⟨-τd, le_rfl, neg_nonpos.mpr hτ.le⟩ 0)

theorem hillDDEDrift_def (τd : ℝ) (hτ : 0 < τd) (φ : HistorySpace τd 1) :
    hillDDEDrift τd hτ φ = WithLp.toLp 2 fun _ : Fin 1 ↦
      hillDDERhs (φ ⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩ 0)
        (φ ⟨-τd, le_rfl, neg_nonpos.mpr hτ.le⟩ 0) := by rfl

@[simp, grind =]
theorem hillDDEDrift_apply (τd : ℝ) (hτ : 0 < τd) (φ : HistorySpace τd 1) (i : Fin 1) :
    hillDDEDrift τd hτ φ i = hillDDERhs (φ ⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩ 0)
      (φ ⟨-τd, le_rfl, neg_nonpos.mpr hτ.le⟩ 0) := by rfl

/-- Positivity and unit upper bound of the Hill nonlinearity, and zero-state evaluation. -/
theorem hillDDERhs_bounds_and_zero (xd : ℝ) :
    0 < 1 / (1 + xd ^ 2) ∧ 1 / (1 + xd ^ 2) ≤ 1 ∧ hillDDERhs 0 0 = 1 := by
  refine ⟨by positivity, div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg xd)), ?_⟩
  norm_num [hillDDERhs_def]

/-- Right-hand side of the 2D tumor–immune interaction DDE (`\label{eq:tum}`, `main.tex:1179–1193`,
$\tau_d = 1.636$) using exact v2 coefficients. -/
noncomputable def tumorImmuneDDERhs (xCurr xDelayed : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(441 / 10000 : ℝ) + (6913 / 10000 : ℝ) * ((xDelayed 0 * xDelayed 1) / (1 + xDelayed 1)) -
        (384 / 10000 : ℝ) * (xDelayed 0 * xDelayed 1) - (2288 / 10000 : ℝ) * xCurr 0,
      xCurr 1 * (1 - (4038 / 100000 : ℝ) * xCurr 1) - xCurr 0 * xCurr 1]

theorem tumorImmuneDDERhs_def (xCurr xDelayed : EuclideanSpace ℝ (Fin 2)) :
    tumorImmuneDDERhs xCurr xDelayed = WithLp.toLp 2
      ![(441 / 10000 : ℝ) + (6913 / 10000 : ℝ) * ((xDelayed 0 * xDelayed 1) / (1 + xDelayed 1)) -
          (384 / 10000 : ℝ) * (xDelayed 0 * xDelayed 1) - (2288 / 10000 : ℝ) * xCurr 0,
        xCurr 1 * (1 - (4038 / 100000 : ℝ) * xCurr 1) - xCurr 0 * xCurr 1] := by rfl

/-- Vector-field drift $f(\varphi) \in \mathbb{R}^2$ for the tumor–immune interaction DDE
(`\label{eq:tum}`, `main.tex:1179–1193`). -/
noncomputable def tumorImmuneDDEDrift (τd : ℝ) (hτ : 0 < τd) (φ : HistorySpace τd 2) :
    EuclideanSpace ℝ (Fin 2) :=
  tumorImmuneDDERhs (φ ⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩)
    (φ ⟨-τd, le_rfl, neg_nonpos.mpr hτ.le⟩)

theorem tumorImmuneDDEDrift_def (τd : ℝ) (hτ : 0 < τd) (φ : HistorySpace τd 2) :
    tumorImmuneDDEDrift τd hτ φ = tumorImmuneDDERhs (φ ⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩)
      (φ ⟨-τd, le_rfl, neg_nonpos.mpr hτ.le⟩) := by rfl

/-- Zero-state evaluation of the tumor–immune DDE right-hand side (`main.tex:1179–1193`). -/
theorem tumorImmuneDDERhs_zero :
    tumorImmuneDDERhs 0 0 0 = (441 / 10000 : ℝ) ∧ tumorImmuneDDERhs 0 0 1 = 0 := by
  simp [tumorImmuneDDERhs_def]

/-- Step-wise mean prediction error $\mu_{z_k} = \frac{1}{N_{\mathrm{test}}}
\sum_{i=1}^{N_{\mathrm{test}}} \|z_k^{(i)} - \hat{z}_k^{(i)}\|$ (`main.tex:1196`, instantiated with
$N_{\mathrm{test}} = 100$ test trajectories in the numerical experiments). -/
noncomputable def stepwiseMeanPredictionError {M n Ntest : ℕ}
    (zTrue zPred : Fin Ntest → DiscretizedSpace M n) : ℝ :=
  (Ntest : ℝ)⁻¹ * ∑ i : Fin Ntest, ‖zTrue i - zPred i‖

theorem stepwiseMeanPredictionError_def {M n Ntest : ℕ}
    (zTrue zPred : Fin Ntest → DiscretizedSpace M n) :
    stepwiseMeanPredictionError zTrue zPred =
      (Ntest : ℝ)⁻¹ * ∑ i : Fin Ntest, ‖zTrue i - zPred i‖ := by rfl

theorem stepwiseMeanPredictionError_nonneg {M n Ntest : ℕ}
    (zTrue zPred : Fin Ntest → DiscretizedSpace M n) :
    0 ≤ stepwiseMeanPredictionError zTrue zPred :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-! ### 2. Genuine Retarded Shift Semiflow and Joint Non-Vacuity (Standard Axioms Only) -/

private def clampHistoryPt (r : ℝ) : Set.Icc (-1 : ℝ) 0 :=
  ⟨max (-1) (min 0 r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma continuous_clampHistoryPt : Continuous clampHistoryPt :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampHistoryPt_of_mem_Icc {θ : Set.Icc (-1 : ℝ) 0} : clampHistoryPt θ.1 = θ := by
  ext; simp [clampHistoryPt, min_eq_right θ.2.2, max_eq_right θ.2.1]

private lemma clampHistoryPt_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    clampHistoryPt r = ⟨0, by norm_num, le_rfl⟩ := by
  ext; simp [clampHistoryPt, min_eq_left hr]

private lemma abs_clampHistoryPt_sub_le (r₁ r₂ : ℝ) :
    |(clampHistoryPt r₁ : ℝ) - (clampHistoryPt r₂ : ℝ)| ≤ |r₁ - r₂| := by
  have hle : ∀ a b : ℝ, (clampHistoryPt a : ℝ) - (clampHistoryPt b : ℝ) ≤ |a - b| := fun a b ↦ by
    have hmin : min 0 a ≤ min 0 b + |a - b| := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith [abs_nonneg (a - b)]) (by linarith [le_abs_self (a - b)])
    have hmax : max (-1) (min 0 a) ≤ max (-1) (min 0 b) + |a - b| := by
      rw [← max_add_add_right]
      exact max_le_max (by linarith [abs_nonneg (a - b)]) hmin
    dsimp [clampHistoryPt]; linarith
  exact abs_le.mpr ⟨by linarith [hle r₂ r₁, abs_sub_comm r₁ r₂], hle r₁ r₂⟩

private def shiftSemiflow (t : ℝ) (φ : HistorySpace 1 1) : HistorySpace 1 1 :=
  ⟨fun θ ↦ φ (clampHistoryPt (t + θ.1)),
   φ.continuous.comp (continuous_clampHistoryPt.comp (continuous_const.add continuous_subtype_val))⟩

private lemma shiftSemiflow_mapsTo (t : ℝ) :
    Set.MapsTo (shiftSemiflow t) (operationalDomain 1 1 2 2) (operationalDomain 1 1 2 2) := by
  intro η hη; rw [mem_operationalDomain_iff] at hη ⊢
  refine ⟨(ContinuousMap.norm_le _ (by norm_num)).mpr fun θ ↦
      (ContinuousMap.norm_coe_le_norm η _).trans hη.1, fun θ₁ θ₂ ↦ ?_⟩
  calc ‖shiftSemiflow t η θ₁ - shiftSemiflow t η θ₂‖
      ≤ 2 * |(clampHistoryPt (t + θ₁.1) : ℝ) - (clampHistoryPt (t + θ₂.1) : ℝ)| := hη.2 _ _
    _ ≤ 2 * |(t + θ₁.1) - (t + θ₂.1)| :=
        mul_le_mul_of_nonneg_left (abs_clampHistoryPt_sub_le _ _) (by norm_num)
    _ = 2 * |θ₁.1 - θ₂.1| := by ring_nf

private lemma clampHistoryPt_add_clampHistoryPt {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (θ : Set.Icc (-1 : ℝ) 0) :
    clampHistoryPt (s + (clampHistoryPt (t + θ.1) : ℝ)) = clampHistoryPt (s + t + θ.1) := by
  have h1 : -1 ≤ min 0 (t + θ.1) := le_min (by norm_num) (by linarith [θ.2.1])
  have h2 : -1 ≤ min 0 (s + t + θ.1) := le_min (by norm_num) (by linarith [θ.2.1])
  have h3 : -1 ≤ min 0 (s + min 0 (t + θ.1)) := le_min (by norm_num) (by linarith)
  ext; change max (-1) (min 0 (s + max (-1) (min 0 (t + θ.1)))) = max (-1) (min 0 (s + t + θ.1))
  rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
  by_cases h : t + θ.1 ≤ 0
  · simp [min_eq_right h, add_assoc]
  · simp [min_eq_left (le_of_not_ge h), min_eq_left hs,
      min_eq_left (by linarith [le_of_not_ge h] : 0 ≤ s + t + θ.1)]

private lemma shiftSemiflow_isDDESemiflow :
    IsDDESemiflow (Set.univ : Set (HistorySpace 1 1))
      (fun _ : HistorySpace 1 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) 2 2 1 2 shiftSemiflow where
  forwardInvariant :=
    { τd_pos := by norm_num, γ_pos := by norm_num, Lθ_pos := by norm_num
      tf_pos := by norm_num, tf_lt_tW := by norm_num, domain_subset := Set.subset_univ _
      flow_zero := fun η _ ↦ by
        ext θ i; change η (clampHistoryPt (0 + θ.1)) i = η θ i; simp [clampHistoryPt_of_mem_Icc]
      mapsTo := fun t _ ↦ shiftSemiflow_mapsTo t }
  semigroup := fun s t hs ht _ η _ ↦ by
    ext θ i
    change η (clampHistoryPt (s + t + θ.1)) i =
      η (clampHistoryPt (s + (clampHistoryPt (t + θ.1) : ℝ))) i
    rw [clampHistoryPt_add_clampHistoryPt hs ht θ]
  solves_dde := fun φ₀ _ ↦ by
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ φ₀ (clampHistoryPt r)
    refine ⟨x, φ₀.continuous.comp continuous_clampHistoryPt, ?_,
      fun t _ ↦ by ext θ i; rw [historySegment_apply]; rfl⟩
    rw [isDDESolution_def]
    refine ⟨by norm_num, ?_, fun r hr ↦ ⟨trivial, ?_⟩⟩
    · ext θ i; rw [historySegment_apply]; simp [x, clampHistoryPt_of_mem_Icc]
    · have hc : ∀ u ∈ Set.Ici (0 : ℝ), x u = φ₀ ⟨0, by norm_num, le_rfl⟩ := fun u hu ↦ by
        simp [x, clampHistoryPt_of_nonneg hu]
      exact (hasDerivWithinAt_const r (Set.Ici 0) _).congr hc (hc r hr.1)

private noncomputable def shiftOneCLM : HistorySpace 1 1 →L[ℝ] HistorySpace 1 1 :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ContinuousMap.const (Set.Icc (-1 : ℝ) 0) (φ ⟨0, by norm_num, le_rfl⟩)
      map_add' := fun _ _ ↦ by ext θ i; rfl
      map_smul' := fun _ _ ↦ by ext θ i; rfl }
    1 fun φ ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg φ)]
      exact fun _ ↦ ContinuousMap.norm_coe_le_norm φ _

private lemma shiftSemiflow_one_eq_shiftOneCLM : shiftSemiflow 1 = ⇑shiftOneCLM := by
  ext φ θ i; change φ (clampHistoryPt (1 + θ.1)) i = (shiftOneCLM φ θ) i
  rw [clampHistoryPt_of_nonneg (by linarith [θ.2.1])]; rfl

private lemma shiftSemiflow_one_hasRegularFlowMap :
    HasRegularFlowMap 1 1 2 2 1 1 (shiftSemiflow 1) where
  LF_pos := by norm_num
  DbarF_pos := by norm_num
  mapsTo := shiftSemiflow_mapsTo 1
  exists_open_contDiffOn := ⟨Set.univ, isOpen_univ, Set.subset_univ _,
    shiftSemiflow_one_eq_shiftOneCLM ▸ (shiftOneCLM.contDiff (n := (2 : ℕ))).contDiffOn⟩
  lipschitzOn := fun η₁ _ η₂ _ ↦ by
    rw [shiftSemiflow_one_eq_shiftOneCLM, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _))
  hessian_bound := fun η _ ↦ by
    rw [shiftSemiflow_one_eq_shiftOneCLM]
    have hconst : fderiv ℝ (iteratedFDeriv ℝ 1 ⇑shiftOneCLM) η = 0 := by
      have heq : iteratedFDeriv ℝ 1 ⇑shiftOneCLM = fun _ ↦ (continuousMultilinearCurryFin1 ℝ
          (HistorySpace 1 1) (HistorySpace 1 1)).symm shiftOneCLM := by
        ext x m; simp [iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv]
      rw [heq, fderiv_const_apply]
    have hzero : iteratedFDeriv ℝ 2 ⇑shiftOneCLM η = 0 := by
      ext m : 1; rw [iteratedFDeriv_succ_apply_left, hconst]; simp
    rw [hzero, norm_zero]; exact zero_le_one

private noncomputable def e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
private lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

private noncomputable def affineHistory (a b : ℝ) : HistorySpace 1 1 :=
  ⟨fun θ ↦ (a * θ.1 + b) • e₀,
   ((continuous_const.mul continuous_subtype_val).add continuous_const).smul continuous_const⟩

private lemma affineHistory_mem_operationalDomain {a b : ℝ} (ha : |a| ≤ 2)
    (hb : ∀ θ : Set.Icc (-1 : ℝ) 0, |a * θ.1 + b| ≤ 2) :
    affineHistory a b ∈ operationalDomain 1 1 2 2 := by
  rw [mem_operationalDomain_iff]
  refine ⟨(ContinuousMap.norm_le _ (by norm_num)).mpr fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · simpa [affineHistory, norm_smul, norm_e₀] using hb θ
  · have hsub : affineHistory a b θ₁ - affineHistory a b θ₂ = (a * (θ₁.1 - θ₂.1)) • e₀ := by
      simp only [affineHistory, ContinuousMap.coe_mk, ← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, norm_e₀, mul_one, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

private noncomputable def φ1 : HistorySpace 1 1 := affineHistory (-1 / 2) 0
private noncomputable def φ2 : HistorySpace 1 1 := affineHistory (1 / 2) (1 / 2)

private lemma φ1_mem_operationalDomain : φ1 ∈ operationalDomain 1 1 2 2 :=
  affineHistory_mem_operationalDomain (by norm_num) fun θ ↦
    abs_le.mpr ⟨by linarith [θ.2.2], by linarith [θ.2.1]⟩

private lemma φ2_mem_operationalDomain : φ2 ∈ operationalDomain 1 1 2 2 :=
  affineHistory_mem_operationalDomain (by norm_num) fun θ ↦
    abs_le.mpr ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩

private lemma φ1_nonconst :
    φ1 ⟨-1, le_rfl, neg_nonpos.mpr zero_le_one⟩ ≠
      φ1 ⟨0, neg_nonpos.mpr zero_le_one, le_rfl⟩ := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp [φ1, affineHistory, e₀] at h0

private noncomputable def v0 : DiscretizedSpace 2 1 := 0
private noncomputable def v1 : DiscretizedSpace 2 1 :=
  EuclideanSpace.single ((0 : Fin 2), (0 : Fin 1)) (1 / 2 : ℝ)
private noncomputable def v2 : DiscretizedSpace 2 1 :=
  EuclideanSpace.single ((1 : Fin 2), (0 : Fin 1)) (1 / 2 : ℝ)

private lemma gridPointVal_one_two_one : gridPointVal 1 2 1 = 0 := by
  rw [gridPointVal_def, gridSpacing_def]; norm_num

private lemma samplingCLM_φ1_eq : samplingCLM 1 2 1 (by norm_num) le_rfl φ1 = v1 := by
  ext ⟨j, i⟩; rw [← blockProj_apply, blockProj_samplingCLM]; fin_cases j <;> fin_cases i
  · simp [φ1, affineHistory, e₀, v1]; norm_num
  · simp [φ1, affineHistory, e₀, v1, gridPointVal_one_two_one]

private lemma samplingCLM_φ2_eq : samplingCLM 1 2 1 (by norm_num) le_rfl φ2 = v2 := by
  ext ⟨j, i⟩; rw [← blockProj_apply, blockProj_samplingCLM]; fin_cases j <;> fin_cases i
  · simp [φ2, affineHistory, e₀, v2]
  · simp [φ2, affineHistory, e₀, v2, gridPointVal_one_two_one]

private noncomputable def φNbrConst (p : ℕ) : Fin p → Fin 3 → HistorySpace 1 1 :=
  fun _ ↦ ![0, φ1, φ2]

private lemma φNbrConst_mem (p : ℕ) (ℓ : Fin p) (j : Fin 3) :
    φNbrConst p ℓ j ∈ operationalDomain 1 1 2 2 := by
  fin_cases j
  · exact zero_mem_operationalDomain (by norm_num) (by norm_num)
  · exact φ1_mem_operationalDomain
  · exact φ2_mem_operationalDomain

private lemma zNbrConst_apply (p : ℕ) (ℓ : Fin p) :
    (fun j : Fin 3 ↦ samplingCLM 1 2 1 (by norm_num) le_rfl (φNbrConst p ℓ j)) = ![v0, v1, v2] := by
  ext j idx; fin_cases j
  · simp [φNbrConst, v0]
  · simp [φNbrConst, samplingCLM_φ1_eq]
  · simp [φNbrConst, samplingCLM_φ2_eq]

private lemma rank_localDesignMatrix_eq_three (zℓ : DiscretizedSpace 2 1)
    (zNbr : Fin 3 → DiscretizedSpace 2 1)
    (hdet : (Matrix.of fun i j : Fin 3 ↦
      localDesignMatrix zℓ zNbr (![Sum.inl (), Sum.inr (0, 0), Sum.inr (1, 0)] i) j).det ≠ 0) :
    (localDesignMatrix zℓ zNbr).rank = 2 * 1 + 1 := by
  let r : Fin 3 ↪ Unit ⊕ (Fin 2 × Fin 1) :=
    ⟨![Sum.inl (), Sum.inr ((0 : Fin 2), (0 : Fin 1)), Sum.inr ((1 : Fin 2), (0 : Fin 1))],
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hsub : (localDesignMatrix zℓ zNbr).submatrix r (Embedding.refl (Fin 3)) =
      Matrix.of fun i j : Fin 3 ↦
        localDesignMatrix zℓ zNbr (![Sum.inl (), Sum.inr (0, 0), Sum.inr (1, 0)] i) j := rfl
  have hle : 3 ≤ (localDesignMatrix zℓ zNbr).rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, Embedding.refl (Fin 3), hsub ▸ hdet⟩
  have hge : (localDesignMatrix zℓ zNbr).rank ≤ 3 :=
    (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 3)
  omega

private lemma rank_localDesignMatrix_v0 : (localDesignMatrix v0 ![v0, v1, v2]).rank = 2 * 1 + 1 :=
  rank_localDesignMatrix_eq_three v0 ![v0, v1, v2] (by rw [Matrix.det_fin_three]; simp [v0, v1, v2])

private lemma rank_localDesignMatrix_v1 : (localDesignMatrix v1 ![v0, v1, v2]).rank = 2 * 1 + 1 :=
  rank_localDesignMatrix_eq_three v1 ![v0, v1, v2] (by rw [Matrix.det_fin_three]; simp [v0, v1, v2])

private lemma hasValidLocalDesign_single :
    HasValidLocalDesign 1 2 1 1 3 2 2 1 (fun _ : Fin 1 ↦ 0)
      (fun ℓ j ↦ samplingCLM 1 2 1 (by norm_num) le_rfl (φNbrConst 1 ℓ j)) where
  ρ_pos := by norm_num
  dim_le_d := by decide
  centers_injective := fun a b _ ↦ Subsingleton.elim a b
  centers_mem := fun _ ↦ zero_mem_discretizedDomain (by norm_num) le_rfl (by norm_num) (by norm_num)
  neighbors_mem := fun ℓ j ↦ samplingCLM_mem_discretizedDomain _ _ (φNbrConst_mem 1 ℓ j)
  neighbors_dist_le := fun ℓ j ↦ by
    change ‖(fun j ↦ samplingCLM 1 2 1 (by norm_num) le_rfl (φNbrConst 1 ℓ j)) j - 0‖ ≤ 1
    rw [zNbrConst_apply 1 ℓ]; fin_cases j <;> simp [v0, v1, v2] <;> norm_num
  full_row_rank := fun ℓ ↦ by rw [zNbrConst_apply 1 ℓ]; exact rank_localDesignMatrix_v0

private noncomputable def q21 (ζ : DiscretizedSpace 2 1) : ℝ := 1 + ∑ idx : Fin 2 × Fin 1, ζ idx
private noncomputable abbrev H21 : Type := RKHS.OfKernel (RKHS.outerKernel ℝ q21)

private lemma kernel_H21_apply (x y : DiscretizedSpace 2 1) :
    RKHS.kernel H21 x y 1 = q21 x * q21 y := by
  rw [RKHS.OfKernel.kernel_ofKernel, show RKHS.outerKernel ℝ q21 x y 1 =
      ⟪RKHS.outerKernel ℝ q21 x y 1, (1 : ℝ)⟫_ℝ by simp [RCLike.inner_apply],
        RKHS.outerKernel_inner]
  simp [RCLike.inner_apply, mul_comm]

private lemma norm_kerFun_H21 (ζ : DiscretizedSpace 2 1) : ‖RKHS.kerFun H21 ζ 1‖ = |q21 ζ| := by
  have hsq : ‖RKHS.kerFun H21 ζ 1‖ ^ 2 = |q21 ζ| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, RKHS.kerFun_inner, RKHS.kerFun_apply, kernel_H21_apply]
    simp [RCLike.inner_apply, sq]
  nlinarith [norm_nonneg (RKHS.kerFun H21 ζ 1), abs_nonneg (q21 ζ)]

private lemma norm_kerFun_sub_H21 (ζ₁ ζ₂ : DiscretizedSpace 2 1) :
    ‖RKHS.kerFun H21 ζ₁ 1 - RKHS.kerFun H21 ζ₂ 1‖ = |q21 ζ₁ - q21 ζ₂| := by
  have hsq : ‖RKHS.kerFun H21 ζ₁ 1 - RKHS.kerFun H21 ζ₂ 1‖ ^ 2 = |q21 ζ₁ - q21 ζ₂| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [RKHS.kerFun_inner, RKHS.kerFun_apply, kernel_H21_apply, RCLike.inner_apply,
      map_one, mul_one, sq_abs]
    ring
  nlinarith [norm_nonneg (RKHS.kerFun H21 ζ₁ 1 - RKHS.kerFun H21 ζ₂ 1),
    abs_nonneg (q21 ζ₁ - q21 ζ₂)]

private lemma abs_coord_le_blockSupNorm (ζ : DiscretizedSpace 2 1) (j : Fin 2) :
    |ζ (j, 0)| ≤ blockSupNorm ζ :=
  (by rw [blockProj_apply, Real.norm_eq_abs] : |ζ (j, 0)| = ‖blockProj ζ j 0‖).trans_le
    ((PiLp.norm_apply_le _ _).trans (norm_blockProj_le_blockSupNorm ζ j))

private lemma abs_q21_le {ζ : DiscretizedSpace 2 1}
    (hζ : ζ ∈ discretizedDomain 1 2 1 2 2) : |q21 ζ| ≤ 5 := by
  rw [mem_discretizedDomain_iff] at hζ
  have h0 : |ζ (0, 0)| ≤ 2 := (abs_coord_le_blockSupNorm ζ 0).trans hζ.1
  have h1 : |ζ (1, 0)| ≤ 2 := (abs_coord_le_blockSupNorm ζ 1).trans hζ.1
  rw [show q21 ζ = 1 + ζ (0, 0) + ζ (1, 0) by simp [q21, Fintype.sum_prod_type]; ring]
  calc |1 + ζ (0, 0) + ζ (1, 0)|
      ≤ |1 + ζ (0, 0)| + |ζ (1, 0)| := abs_add_le _ _
    _ ≤ (|(1 : ℝ)| + |ζ (0, 0)|) + |ζ (1, 0)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (1 + 2) + 2 := by norm_num; linarith
    _ = 5 := by norm_num

private lemma abs_q21_sub_le (ζ₁ ζ₂ : DiscretizedSpace 2 1) :
    |q21 ζ₁ - q21 ζ₂| ≤ 2 * blockSupNorm (ζ₁ - ζ₂) := by
  rw [show q21 ζ₁ - q21 ζ₂ = (ζ₁ - ζ₂) (0, 0) + (ζ₁ - ζ₂) (1, 0) by
    simp [q21, Fintype.sum_prod_type]; ring]
  exact (abs_add_le _ _).trans ((add_le_add (abs_coord_le_blockSupNorm _ 0)
    (abs_coord_le_blockSupNorm _ 1)).trans_eq (by ring))

private lemma hasBoundedLipschitzKernelFeatures_H21 :
    HasBoundedLipschitzKernelFeatures 1 2 1 2 2 5 2 H21 where
  C₀_pos := by norm_num
  C₁_pos := by norm_num
  kerFun_norm_le := fun ζ hζ ↦ (norm_kerFun_H21 ζ).symm ▸ abs_q21_le hζ
  kerFun_sub_norm_le := fun ζ₁ _ ζ₂ _ ↦ (norm_kerFun_sub_H21 ζ₁ ζ₂).symm ▸ abs_q21_sub_le ζ₁ ζ₂

private lemma isUnit_kernelMatrix_H21_single :
    IsUnit (kernelMatrix (fun x y ↦ RKHS.kernel H21 y x 1) (fun _ : Fin 1 ↦ 0)) := by
  have heq : kernelMatrix (fun x y ↦ RKHS.kernel H21 y x 1) (fun _ : Fin 1 ↦ 0) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [kernelMatrix_apply, q21]
  rw [heq]; exact isUnit_one

private lemma hkLip_H21 :
    ∀ ζ ∈ discretizedDomain 1 2 1 2 2, ∀ y₁ y₂ : DiscretizedSpace 2 1,
      |RKHS.kernel H21 y₁ ζ 1 - RKHS.kernel H21 y₂ ζ 1| ≤ 10 * ‖y₁ - y₂‖ := by
  intro ζ hζ y₁ y₂
  rw [kernel_H21_apply, kernel_H21_apply, ← sub_mul, abs_mul]
  calc |q21 y₁ - q21 y₂| * |q21 ζ|
      ≤ (2 * blockSupNorm (y₁ - y₂)) * 5 := mul_le_mul (abs_q21_sub_le y₁ y₂) (abs_q21_le hζ)
          (abs_nonneg _) (mul_nonneg (by norm_num) (blockSupNorm_nonneg _))
    _ ≤ (2 * ‖y₁ - y₂‖) * 5 := by gcongr; exact blockSupNorm_le_norm (y₁ - y₂)
    _ = 10 * ‖y₁ - y₂‖ := by ring

/-- **Joint intended-domain non-vacuity (`standard Lean axioms` only, zero megatheorems)**:
simultaneously instantiates `IsDDESemiflow` (for the genuine retarded shift semiflow solving
$\dot{x}(t) = 0$), `HasRegularFlowMap`, `HasValidLocalDesign` (full row rank $nM + 1 = 3$),
`HasBoundedLipschitzKernelFeatures` on a non-constant outer-product RKHS, invertible Gram matrix,
a non-constant history $\phi \in W$, and both Theorem 1 (`norm_surrogateResidualVec_le`) and
Proposition 1 (`norm_exactDiscretizedStep_sub_predictedNextStateVec_combined_le`). -/
theorem exists_joint_nonvacuous_dde_koopman_model :
    ∃ (τd : ℝ) (M n p d : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) (_ : NeZero p)
      (Ω : Set (HistorySpace τd n)) (ddeDrift : HistorySpace τd n → EuclideanSpace ℝ (Fin n))
      (γ Lθ tf tW Δ LF DbarF ρ Lk C₀ C₁ : ℝ)
      (Φ : ℝ → HistorySpace τd n → HistorySpace τd n)
      (F : HistorySpace τd n → HistorySpace τd n)
      (zCenter : Fin p → DiscretizedSpace M n) (φNbr : Fin p → Fin d → HistorySpace τd n)
      (φ : HistorySpace τd n),
      let H := RKHS.OfKernel
        (RKHS.outerKernel ℝ (fun ζ : DiscretizedSpace M n ↦ 1 + ∑ idx : Fin M × Fin n, ζ idx))
      let k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ := fun x y ↦ RKHS.kernel H y x 1
      let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
      let zNbr := fun ℓ j ↦ samplingCLM τd M n hτ hM (φNbr ℓ j)
      let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ)
        (fun j ↦ exactDiscretizedStep τd M n hτ hM F (φNbr ℓ j))
      let Kinv := (kernelMatrix k zCenter)⁻¹; let Zbar := maxDesignPinvNorm zCenter zNbr
      let A := dataSurrogateMatrix k zCenter Fhat Kinv
      let z := samplingCLM τd M n hτ hM φ; let zSucc := exactDiscretizedStep τd M n hτ hM F φ
      IsDDESemiflow Ω ddeDrift γ Lθ tf tW Φ ∧ Δ ∈ Set.Ioc 0 tf ∧ F = Φ Δ ∧
        HasRegularFlowMap τd n γ Lθ LF DbarF F ∧
        (∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ) ∧
        HasValidLocalDesign τd M n p d γ Lθ ρ zCenter zNbr ∧
        HasBoundedLipschitzKernelFeatures τd M n γ Lθ C₀ C₁ H ∧ IsUnit (kernelMatrix k zCenter) ∧
        (∃ ℓ : Fin p, ∃ j₁ j₂ : Fin d,
          RKHS.kerFun H (zNbr ℓ j₁) 1 ≠ RKHS.kerFun H (zNbr ℓ j₂) 1) ∧
        φ ∈ operationalDomain τd n γ Lθ ∧
        φ ⟨-τd, le_rfl, neg_nonpos.mpr hτ.le⟩ ≠ φ ⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩ ∧
        0 ≤ Lk ∧ (∀ ζ ∈ discretizedDomain τd M n γ Lθ, ∀ y₁ y₂ : DiscretizedSpace M n,
          |k y₁ ζ - k y₂ ζ| ≤ Lk * ‖y₁ - y₂‖) ∧
        ‖surrogateResidualVec τd M n hτ hM F (fun ℓ ζ ↦ Ψ ℓ ζ) A φ‖ ≤
          totalDiscretizationErrorConst C₀ C₁ d M p Lk LF Lθ Zbar Ψ Kinv * gridSpacing τd M +
            interpolationErrorConst C₀ C₁ LF p Ψ Kinv * centerFillDistance τd M n p γ Lθ zCenter +
            regressionErrorConst C₀ d p Lk Zbar (inducedFlowHessianBound M DbarF) Ψ Kinv * ρ ^ 2 ∧
        ‖zSucc - predictedNextStateVec zCenter Kinv A (fun ℓ w ↦ Ψ ℓ w) z‖ ≤
          stateReconstructionLipschitzConst C₁ zCenter Kinv Ψ *
              centerFillDistance τd M n p γ Lθ zCenter +
            ‖centerCoordMatrix zCenter * Kinv‖ *
              (totalDiscretizationErrorConst C₀ C₁ d M p Lk LF Lθ Zbar Ψ Kinv * gridSpacing τd M +
                interpolationErrorConst C₀ C₁ LF p Ψ Kinv *
                  centerFillDistance τd M n p γ Lθ zCenter +
                regressionErrorConst C₀ d p Lk Zbar (inducedFlowHessianBound M DbarF) Ψ Kinv *
                  ρ ^ 2) := by
  refine ⟨1, 2, 1, 1, 3, by norm_num, le_rfl, ⟨by decide⟩, Set.univ, fun _ ↦ 0,
    2, 2, 1, 2, 1, 1, 1, 1, 10, 5, 2, shiftSemiflow, shiftSemiflow 1,
    fun _ ↦ 0, φNbrConst 1, φ1, ?_⟩
  have hΦ := shiftSemiflow_isDDESemiflow; have hΔ : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, le_rfl⟩
  have hF := shiftSemiflow_one_hasRegularFlowMap; have hDesign := hasValidLocalDesign_single
  have hK := hasBoundedLipschitzKernelFeatures_H21; have hKunit := isUnit_kernelMatrix_H21_single
  have hNonConstKer : ∃ ℓ : Fin 1, ∃ j₁ j₂ : Fin 3,
      RKHS.kerFun H21 (samplingCLM 1 2 1 (by norm_num) le_rfl (φNbrConst 1 ℓ j₁)) 1 ≠
        RKHS.kerFun H21 (samplingCLM 1 2 1 (by norm_num) le_rfl (φNbrConst 1 ℓ j₂)) 1 := by
    refine ⟨0, 0, 1, fun heq ↦ ?_⟩
    have hval := congrArg (fun f : H21 ↦ f v0) heq
    rw [RKHS.kerFun_apply, RKHS.kerFun_apply, kernel_H21_apply, kernel_H21_apply,
      show samplingCLM 1 2 1 (by norm_num) le_rfl (φNbrConst 1 0 0) = v0 by simp [φNbrConst, v0],
      show samplingCLM 1 2 1 (by norm_num) le_rfl (φNbrConst 1 0 1) = v1 by
        simp [φNbrConst, samplingCLM_φ1_eq]] at hval
    simp [v0, v1, q21] at hval
  have hkLip : ∀ ζ ∈ discretizedDomain 1 2 1 2 2, ∀ y₁ y₂ : DiscretizedSpace 2 1,
      |RKHS.kernel H21 ζ y₁ 1 - RKHS.kernel H21 ζ y₂ 1| ≤ 10 * ‖y₁ - y₂‖ := fun ζ hζ y₁ y₂ ↦ by
    rw [kernel_H21_apply ζ y₁, kernel_H21_apply ζ y₂, mul_comm (q21 ζ), mul_comm (q21 ζ)]
    simpa only [kernel_H21_apply] using hkLip_H21 ζ hζ y₁ y₂
  have hThm1 := norm_surrogateResidualVec_le (M := 2) (n := 1) (p := 1) (d := 3)
    (hLk := by norm_num) le_rfl hΦ.forwardInvariant hΔ hK rfl hF (φNbrConst_mem 1) hDesign
    hKunit hkLip_H21 φ1_mem_operationalDomain
  have hProp1 := norm_exactDiscretizedStep_sub_predictedNextStateVec_combined_le
    (M := 2) (n := 1) (p := 1) (d := 3) (hLk := by norm_num) le_rfl hΦ.forwardInvariant hΔ
    hK rfl hF (φNbrConst_mem 1) hDesign hKunit hkLip_H21 φ1_mem_operationalDomain
  exact ⟨hΦ, hΔ, rfl, hF, φNbrConst_mem 1, hDesign, hK, hKunit, hNonConstKer,
    φ1_mem_operationalDomain, φ1_nonconst, by norm_num, hkLip, hThm1, hProp1⟩

/-! ### 3. Wendland-$C^2$ Surrogate and State Reconstruction Witness -/

private noncomputable def zCenterTwo : Fin 2 → DiscretizedSpace 2 1 := ![v0, v1]

private lemma zCenterTwo_injective : Function.Injective zCenterTwo := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    have hv := congrArg (fun z : DiscretizedSpace 2 1 ↦ z ((0 : Fin 2), (0 : Fin 1))) hab
    simp [zCenterTwo, v0, v1] at hv

private lemma hasValidLocalDesign_two :
    HasValidLocalDesign 1 2 1 2 3 2 2 1 zCenterTwo
      (fun ℓ j ↦ samplingCLM 1 2 1 (by norm_num) le_rfl (φNbrConst 2 ℓ j)) where
  ρ_pos := by norm_num
  dim_le_d := by decide
  centers_injective := zCenterTwo_injective
  centers_mem := fun ℓ ↦ by
    fin_cases ℓ
    · simpa [zCenterTwo, v0] using zero_mem_discretizedDomain (τd := 1) (M := 2) (n := 1) (γ := 2)
        (Lθ := 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
    · simpa [zCenterTwo, samplingCLM_φ1_eq] using samplingCLM_mem_discretizedDomain (τd := 1)
        (M := 2) (n := 1) (γ := 2) (Lθ := 2) (by norm_num) le_rfl φ1_mem_operationalDomain
  neighbors_mem := fun ℓ j ↦ samplingCLM_mem_discretizedDomain _ _ (φNbrConst_mem 2 ℓ j)
  neighbors_dist_le := fun ℓ j ↦ by
    change ‖(fun j ↦ samplingCLM 1 2 1 (by norm_num) le_rfl (φNbrConst 2 ℓ j)) j -
      zCenterTwo ℓ‖ ≤ 1
    rw [zNbrConst_apply 2 ℓ]; fin_cases ℓ <;> fin_cases j
    · simp [zCenterTwo, v0]
    · simp [zCenterTwo, v0, v1]; norm_num
    · simp [zCenterTwo, v0, v2]; norm_num
    · simp [zCenterTwo, v0, v1]; norm_num
    · simp [zCenterTwo, v1]
    · exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
        simp [zCenterTwo, v1, v2, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; norm_num)
  full_row_rank := fun ℓ ↦ by
    rw [zNbrConst_apply 2 ℓ]; fin_cases ℓ
    · exact rank_localDesignMatrix_v0
    · exact rank_localDesignMatrix_v1

/-- **Wendland-$C^2$ surrogate & state-reconstruction witness**: instantiates `WendlandRKHS`
at $M = 2, n = 1, p = 2, d = 3$ with two distinct centers $z_0 = 0, z_1 = v_1$, full row rank $3$
at both centers, nonsingular Wendland kernel matrix $K_{\mathds{X}}$, and simultaneous firing of
`norm_surrogateResidualVec_wendlandKernel1_le` and
`norm_exactDiscretizedStep_sub_predictedNextStateVec_wendlandKernel1_le` on the non-constant
history $\phi_1$. -/
theorem exists_wendlandKernel1_surrogate_and_reconstruction_witness :
    ∃ (τd : ℝ) (M n p d : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) (hn : 1 ≤ n) (_ : NeZero p)
      (Ω : Set (HistorySpace τd n)) (ddeDrift : HistorySpace τd n → EuclideanSpace ℝ (Fin n))
      (γ Lθ tf tW Δ LF DbarF ρ : ℝ)
      (Φ : ℝ → HistorySpace τd n → HistorySpace τd n)
      (F : HistorySpace τd n → HistorySpace τd n)
      (zCenter : Fin p → DiscretizedSpace M n) (φNbr : Fin p → Fin d → HistorySpace τd n)
      (φ : HistorySpace τd n),
      let H := WendlandRKHS M n (Nat.le_of_succ_le hM) hn
      let Ψ : Fin p → H := fun ℓ ↦ RKHS.kerFun H (zCenter ℓ) 1
      let zNbr := fun ℓ j ↦ samplingCLM τd M n hτ hM (φNbr ℓ j)
      let Fhat := fun ℓ ↦ estimatedLocalFlow (zCenter ℓ) (zNbr ℓ)
        (fun j ↦ exactDiscretizedStep τd M n hτ hM F (φNbr ℓ j))
      let Kinv := (kernelMatrix (wendlandKernel1 M n) zCenter)⁻¹
      let Zbar := maxDesignPinvNorm zCenter zNbr
      let A := dataSurrogateMatrix (wendlandKernel1 M n) zCenter Fhat Kinv
      let z := samplingCLM τd M n hτ hM φ; let zSucc := exactDiscretizedStep τd M n hτ hM F φ
      IsDDESemiflow Ω ddeDrift γ Lθ tf tW Φ ∧ Δ ∈ Set.Ioc 0 tf ∧ F = Φ Δ ∧
        HasRegularFlowMap τd n γ Lθ LF DbarF F ∧
        (∀ ℓ : Fin p, ∀ j : Fin d, φNbr ℓ j ∈ operationalDomain τd n γ Lθ) ∧
        HasValidLocalDesign τd M n p d γ Lθ ρ zCenter zNbr ∧ Function.Injective zCenter ∧
        IsUnit (kernelMatrix (wendlandKernel1 M n) zCenter) ∧ φ ∈ operationalDomain τd n γ Lθ ∧
        φ ⟨-τd, le_rfl, neg_nonpos.mpr hτ.le⟩ ≠ φ ⟨0, neg_nonpos.mpr hτ.le, le_rfl⟩ ∧
        ‖surrogateResidualVec τd M n hτ hM F (fun ℓ ζ ↦ wendlandKernel1 M n (zCenter ℓ) ζ)
            A φ‖ ≤
          totalDiscretizationErrorConst 1 (wendlandLipConst M n) d M p (wendlandKernelLipConst M n)
              LF Lθ Zbar Ψ Kinv * gridSpacing τd M +
            interpolationErrorConst 1 (wendlandLipConst M n) LF p Ψ Kinv *
              centerFillDistance τd M n p γ Lθ zCenter +
            regressionErrorConst 1 d p (wendlandKernelLipConst M n) Zbar
              (inducedFlowHessianBound M DbarF) Ψ Kinv * ρ ^ 2 ∧
        ‖zSucc - predictedNextStateVec zCenter Kinv A
            (fun ℓ ζ ↦ wendlandKernel1 M n (zCenter ℓ) ζ) z‖ ≤
          stateReconstructionLipschitzConst (wendlandLipConst M n) zCenter Kinv Ψ *
              centerFillDistance τd M n p γ Lθ zCenter +
            ‖centerCoordMatrix zCenter * Kinv‖ *
              (totalDiscretizationErrorConst 1 (wendlandLipConst M n) d M p
                  (wendlandKernelLipConst M n) LF Lθ Zbar Ψ Kinv * gridSpacing τd M +
                interpolationErrorConst 1 (wendlandLipConst M n) LF p Ψ Kinv *
                  centerFillDistance τd M n p γ Lθ zCenter +
                regressionErrorConst 1 d p (wendlandKernelLipConst M n) Zbar
                  (inducedFlowHessianBound M DbarF) Ψ Kinv * ρ ^ 2) := by
  refine ⟨1, 2, 1, 2, 3, by norm_num, le_rfl, le_rfl, ⟨by decide⟩, Set.univ, fun _ ↦ 0,
    2, 2, 1, 2, 1, 1, 1, 1, shiftSemiflow, shiftSemiflow 1, zCenterTwo, φNbrConst 2, φ1, ?_⟩
  have hΦ := shiftSemiflow_isDDESemiflow; have hΔ : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, le_rfl⟩
  have hF := shiftSemiflow_one_hasRegularFlowMap; have hDesign := hasValidLocalDesign_two
  have hKunit : IsUnit (kernelMatrix (wendlandKernel1 2 1) zCenterTwo) :=
    isUnit_kernelMatrix_wendlandKernel1 (M := 2) (n := 1) (by omega) le_rfl zCenterTwo_injective
  have hThm1 := norm_surrogateResidualVec_wendlandKernel1_le (M := 2) (n := 1) (p := 2) (d := 3)
    le_rfl le_rfl hΦ.forwardInvariant hΔ rfl hF (φNbrConst_mem 2) hDesign φ1_mem_operationalDomain
  have hProp1 := norm_exactDiscretizedStep_sub_predictedNextStateVec_wendlandKernel1_le
    (M := 2) (n := 1) (p := 2) (d := 3) le_rfl le_rfl hΦ.forwardInvariant hΔ rfl hF
    (φNbrConst_mem 2) hDesign φ1_mem_operationalDomain
  exact ⟨hΦ, hΔ, rfl, hF, φNbrConst_mem 2, hDesign, zCenterTwo_injective, hKunit,
    φ1_mem_operationalDomain, φ1_nonconst, hThm1, hProp1⟩

end Papers.arxiv_2604_03086
