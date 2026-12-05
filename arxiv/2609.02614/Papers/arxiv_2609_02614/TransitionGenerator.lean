module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Basic
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2609_02614.FoldExample
public import Papers.arxiv_2609_02614.MetastableDoob
public import Papers.arxiv_2609_02614.Sensitivity
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Process.HittingTime
import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Probability.BrownianMotion.Integral.Integrable
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Coarse Transition Blocks, Reduced Markov Generator, Fold Hazards, and Girsanov--Doob Control

Formalizes Sections 5.3, 5.4, and 6 of Chekroun and Lucarini (`arXiv:2609.02614v1`):

1. **Coarse metastable projection & semigroup reduction (Sec. 5.3, Eqs. 97--120)**:
   `wellIndicatorLp`, `coarseProj` (`𝒫_ε`), `coarseLift` (`ℐ_ε`), `coarseCondExp` (`𝒞_ε`),
   idempotence, self-adjointness, Pythagorean norm contraction, `IsTransitionBlock`, projected
   semigroup approximations `norm_coarseCondExp_comp_sub_le` and
   `norm_coarseCondExp_op_coarseLift_eigenvector_le`, and in-well deformation error bounds.
2. **Reduced transition generator `Q_ε`, spectral recovery & Freidlin--Wentzell rates**:
   `exitDestProb`, `reducedTransitionMatrix` via `ProbabilityTheory.jumpRateMatrix`,
   `isMarkovGenerator_reducedTransitionMatrix`, Geršgorin half-plane `re_le_zero_of_mulVec_eq_smul`,
   infinitesimal label limit `tendsto_labelExpectation_sub_div_right` from QSD exponential
   survival and exit commitment, stochasticity of `exp (t • Q)`, complex lag-`τ` eigenvector
   recovery `lagMatrix_eigenvector_resonance_recovery`, and multi-channel Freidlin--Wentzell
   quasipotential asymptotics `fwMultiChannelRate_isEquivalent`.
3. **Fold hazards (`escapeHazard`) & multidimensional Girsanov--Doob control (Sec. 5.4, Sec. 6)**:
   unifies `jumpHazardConst` with `FoldExample.escapeHazard` and `exp (T • Q)` on two-state
   irreversible exit, defines time-dependent `koopmanControlTime` / `survivalControlTime` and
   proves `T → ∞` convergence to `qControl`, and proves multidimensional `ℝ^q` Girsanov drift
   change, unbiased killed-estimator reweighting (`girsanov_unbiased_killed_estimator`), and
   Itô-derived zero-variance optimality of `koopmanControlTime`
   (`girsanov_zero_variance_of_koopman_control`) on `MultiWienerSpace (Fin q)`, plus a 2-state
   reduced transition witness.

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2609_02614

section MatrixExpEigenvector

private lemma matrix_map_ofReal_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (n : ℕ) :
    (Q ^ n).map Complex.ofReal = (Q.map Complex.ofReal) ^ n := by
  induction n with
  | zero => ext i j; simp [Matrix.one_apply, apply_ite]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma matrix_pow_mulVec_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [CommRing K] (A : Matrix ι ι K) {v : ι → K} {ζ : K}
    (heig : A.mulVec v = ζ • v) (n : ℕ) :
    (A ^ n).mulVec v = ζ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

/-- **Complex semigroup eigenvector scaling (Eqs. 113--116)**:
`(NormedSpace.exp (t • Q)).map Complex.ofReal *ᵥ v = exp (t ζ) • v` whenever `Q *ᵥ v = ζ • v`. -/
theorem exp_smul_mulVec_of_complex_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {v : ι → ℂ} {ζ : ℂ}
    (heig : (Q.map Complex.ofReal).mulVec v = ζ • v) (t : ℝ) :
    ((NormedSpace.exp (t • Q)).map Complex.ofReal).mulVec v = Complex.exp ((t : ℂ) * ζ) • v := by
  open scoped Matrix.Norms.Operator in
  let act : Matrix ι ι ℝ →+ (ι → ℂ) :=
    { toFun := fun A ↦ (A.map Complex.ofReal).mulVec v
      map_zero' := by ext i; simp [Matrix.mulVec, dotProduct]
      map_add' := fun A B ↦ by
        ext i; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib] }
  have hcont : Continuous act := continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦
      (Complex.continuous_ofReal.comp (continuous_apply_apply i j)).mul continuous_const
  have hlhs : HasSum
      (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * ζ) ^ n) • v)
      (((NormedSpace.exp (t • Q)).map Complex.ofReal).mulVec v) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).map act hcont
    refine h.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def]
    symm
    have hmap : (((n.factorial : ℝ)⁻¹) • ((t • Q) ^ n)).map Complex.ofReal =
        ((n.factorial : ℂ)⁻¹ * (t : ℂ) ^ n) • (Q.map Complex.ofReal) ^ n := by
      rw [smul_pow, smul_smul, ← matrix_map_ofReal_pow]
      ext i j; simp
    change ((((n.factorial : ℝ)⁻¹) • ((t • Q) ^ n)).map Complex.ofReal).mulVec v = _
    rw [hmap, Matrix.smul_mulVec,
      matrix_pow_mulVec_of_eigenvector (Q.map Complex.ofReal) heig n, smul_smul, mul_pow]
    congr 1; ring
  have hscalar : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * ((t : ℂ) * ζ) ^ n)
      (Complex.exp ((t : ℂ) * ζ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) * ζ)).congr_fun fun n ↦ by
      rw [smul_eq_mul]
  exact hlhs.unique (hscalar.smul_const v)

end MatrixExpEigenvector

section CoarseProjectionAndSubspace

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

/-- Indicator observable `1_S` in `Lp ℂ 2 μ`. -/
def wellIndicatorLp {S : Set α} (hS : MeasurableSet S) : Lp ℂ 2 μ :=
  indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℂ)

theorem wellIndicatorLp_def {S : Set α} (hS : MeasurableSet S) :
    wellIndicatorLp μ hS = indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℂ) := by
  rw [wellIndicatorLp]

theorem wellIndicatorLp_coeFn {S : Set α} (hS : MeasurableSet S) :
    (wellIndicatorLp μ hS : α → ℂ) =ᵐ[μ] S.indicator (fun _ ↦ (1 : ℂ)) :=
  indicatorConstLp_coeFn

theorem pairL2_wellIndicatorLp_eq {S : Set α} (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    pairL2 μ (wellIndicatorLp μ hS) f = ∫ x in S, (f : α → ℂ) x ∂μ := by
  rw [pairL2_def]
  have hcoe : (fun x ↦ (wellIndicatorLp μ hS : α → ℂ) x * (f : α → ℂ) x) =ᵐ[μ]
      S.indicator (fun x ↦ (f : α → ℂ) x) := by
    filter_upwards [wellIndicatorLp_coeFn μ hS] with x hx
    rw [hx]
    by_cases hxs : x ∈ S <;> simp [hxs]
  rw [integral_congr_ae hcoe, MeasureTheory.integral_indicator hS]

theorem inner_wellIndicatorLp_left {S : Set α} (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    ⟪wellIndicatorLp μ hS, f⟫_ℂ = ∫ x in S, (f : α → ℂ) x ∂μ := by
  rw [L2.inner_def]
  have hcoe : (fun x ↦ inner ℂ ((wellIndicatorLp μ hS : α → ℂ) x) ((f : α → ℂ) x)) =ᵐ[μ]
      S.indicator (fun x ↦ (f : α → ℂ) x) := by
    filter_upwards [wellIndicatorLp_coeFn μ hS] with x hx
    rw [hx]
    by_cases hxs : x ∈ S <;> simp [hxs, RCLike.inner_apply]
  rw [integral_congr_ae hcoe, MeasureTheory.integral_indicator hS]

theorem inner_wellIndicatorLp_right {S : Set α} (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    ⟪f, wellIndicatorLp μ hS⟫_ℂ = starRingEnd ℂ (∫ x in S, (f : α → ℂ) x ∂μ) := by
  rw [← inner_conj_symm, inner_wellIndicatorLp_left]

theorem pairL2_wellIndicatorLp_self {S : Set α} (hS : MeasurableSet S) :
    pairL2 μ (wellIndicatorLp μ hS) (wellIndicatorLp μ hS) = (μ.real S : ℂ) := by
  rw [pairL2_def]
  have hcoe : (fun x ↦ (wellIndicatorLp μ hS : α → ℂ) x *
      (wellIndicatorLp μ hS : α → ℂ) x) =ᵐ[μ] S.indicator (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [wellIndicatorLp_coeFn μ hS] with x hx
    rw [hx]
    by_cases hxs : x ∈ S <;> simp [hxs]
  rw [integral_congr_ae hcoe, MeasureTheory.integral_indicator hS, setIntegral_const,
    Complex.real_smul, mul_one]

theorem pairL2_wellIndicatorLp_of_disjoint {S T : Set α} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hdisj : Disjoint S T) :
    pairL2 μ (wellIndicatorLp μ hS) (wellIndicatorLp μ hT) = 0 := by
  rw [pairL2_def]
  have hcoe : (fun x ↦ (wellIndicatorLp μ hS : α → ℂ) x *
      (wellIndicatorLp μ hT : α → ℂ) x) =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
    filter_upwards [wellIndicatorLp_coeFn μ hS, wellIndicatorLp_coeFn μ hT] with x h1 h2
    rw [h1, h2]
    by_cases hxs : x ∈ S
    · have hxt : x ∉ T := Set.disjoint_left.mp hdisj hxs
      simp [hxs, hxt]
    · simp [hxs]
  rw [integral_congr_ae hcoe, integral_zero]

variable {M : ℕ} (W : Fin M → Set α) (hWm : ∀ a, MeasurableSet (W a))

/-- **Coarse metastable projection** `(𝒫 f)_a = μ(W_a)⁻¹ ∫_{W_a} f dμ` (Eq. 99). -/
def coarseProj : Lp ℂ 2 μ →L[ℂ] (Fin M → ℂ) :=
  ContinuousLinearMap.pi fun a ↦
    ((μ.real (W a) : ℂ)⁻¹ • pairL2BL μ (wellIndicatorLp μ (hWm a)))

theorem coarseProj_def :
    coarseProj μ W hWm = ContinuousLinearMap.pi fun a ↦
      ((μ.real (W a) : ℂ)⁻¹ • pairL2BL μ (wellIndicatorLp μ (hWm a))) := by
  rw [coarseProj]

@[simp, grind =]
theorem coarseProj_apply (f : Lp ℂ 2 μ) (a : Fin M) :
    coarseProj μ W hWm f a = (μ.real (W a) : ℂ)⁻¹ * ∫ x in W a, (f : α → ℂ) x ∂μ := by
  rw [coarseProj_def, ContinuousLinearMap.pi_apply, _root_.smul_apply, smul_eq_mul,
    pairL2BL_apply, pairL2_wellIndicatorLp_eq]

/-- **Coarse lifting map** `(ℐ h)(x) = ∑_a h_a 1_{W_a}(x)` (Eq. 100). -/
def coarseLift : (Fin M → ℂ) →L[ℂ] Lp ℂ 2 μ :=
  ∑ a : Fin M,
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin M ↦ ℂ) a).smulRight
      (wellIndicatorLp μ (hWm a))

theorem coarseLift_def :
    coarseLift μ W hWm = ∑ a : Fin M,
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin M ↦ ℂ) a).smulRight
        (wellIndicatorLp μ (hWm a)) := by
  rw [coarseLift]

@[simp, grind =]
theorem coarseLift_apply (h : Fin M → ℂ) :
    coarseLift μ W hWm h = ∑ a : Fin M, h a • wellIndicatorLp μ (hWm a) := by
  simp [coarseLift_def, ContinuousLinearMap.smulRight_apply]

/-- **Coarse conditional expectation** `𝒞 = ℐ ∘ 𝒫` onto piecewise-constant observables on `{W_a}`
(Eqs. 101--102). -/
def coarseCondExp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (coarseLift μ W hWm).comp (coarseProj μ W hWm)

theorem coarseCondExp_def :
    coarseCondExp μ W hWm = (coarseLift μ W hWm).comp (coarseProj μ W hWm) := by
  rw [coarseCondExp]

theorem coarseCondExp_apply (f : Lp ℂ 2 μ) :
    coarseCondExp μ W hWm f = ∑ a : Fin M,
      ((μ.real (W a) : ℂ)⁻¹ * ∫ x in W a, (f : α → ℂ) x ∂μ) • wellIndicatorLp μ (hWm a) := by
  rw [coarseCondExp_def, ContinuousLinearMap.comp_apply, coarseLift_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [coarseProj_apply]

/-- Left-inverse identity `𝒫 ∘ ℐ = id` on `Fin M → ℂ` for pairwise disjoint positive-mass sets.
-/
theorem coarseProj_comp_coarseLift (hdisj : Pairwise (Function.onFun Disjoint W))
    (hpos : ∀ a, 0 < μ.real (W a)) :
    (coarseProj μ W hWm).comp (coarseLift μ W hWm) = ContinuousLinearMap.id ℂ (Fin M → ℂ) := by
  ext1 h
  ext a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, coarseLift_apply,
    coarseProj_def, ContinuousLinearMap.pi_apply, _root_.smul_apply, smul_eq_mul, map_sum]
  have hsum : (∑ b : Fin M, pairL2BL μ (wellIndicatorLp μ (hWm a))
      (h b • wellIndicatorLp μ (hWm b))) = h a * (μ.real (W a) : ℂ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hdiag : pairL2BL μ (wellIndicatorLp μ (hWm a)) (h a • wellIndicatorLp μ (hWm a)) =
        h a * (μ.real (W a) : ℂ) := by
      rw [pairL2BL_apply, pairL2_smul_right, pairL2_wellIndicatorLp_self]
    have hoff : (∑ b ∈ Finset.univ.erase a, pairL2BL μ (wellIndicatorLp μ (hWm a))
        (h b • wellIndicatorLp μ (hWm b))) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [pairL2BL_apply, pairL2_smul_right,
        pairL2_wellIndicatorLp_of_disjoint μ (hWm a) (hWm b)
          (hdisj (Finset.ne_of_mem_erase hb).symm),
        mul_zero]
    rw [hdiag, hoff, add_zero]
  rw [hsum]
  have hwa : (μ.real (W a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos a).ne'
  field_simp [hwa]

/-- Idempotence `𝒞 ∘ 𝒞 = 𝒞` of the coarse conditional expectation. -/
theorem coarseCondExp_idem (hdisj : Pairwise (Function.onFun Disjoint W))
    (hpos : ∀ a, 0 < μ.real (W a)) :
    (coarseCondExp μ W hWm).comp (coarseCondExp μ W hWm) = coarseCondExp μ W hWm := by
  rw [coarseCondExp_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (coarseProj μ W hWm) (coarseLift μ W hWm),
    coarseProj_comp_coarseLift μ W hWm hdisj hpos, ContinuousLinearMap.id_comp]

/-- Self-adjointness `⟪𝒞 f, g⟫_ℂ = ⟪f, 𝒞 g⟫_ℂ` in `Lp ℂ 2 μ`. -/
theorem inner_coarseCondExp (f g : Lp ℂ 2 μ) :
    ⟪coarseCondExp μ W hWm f, g⟫_ℂ = ⟪f, coarseCondExp μ W hWm g⟫_ℂ := by
  rw [coarseCondExp_apply, coarseCondExp_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_wellIndicatorLp_left, inner_wellIndicatorLp_right,
    map_mul, map_inv₀, Complex.conj_ofReal]
  ring

omit [IsProbabilityMeasure μ] in
private lemma re_inner_self_l2 (x : Lp ℂ 2 μ) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

/-- Pythagorean decomposition `‖𝒞 f‖² + ‖f - 𝒞 f‖² = ‖f‖²` in `L²_μ`. -/
theorem norm_coarseCondExp_sq_add_norm_sub_sq (hdisj : Pairwise (Function.onFun Disjoint W))
    (hpos : ∀ a, 0 < μ.real (W a)) (f : Lp ℂ 2 μ) :
    ‖coarseCondExp μ W hWm f‖ ^ 2 + ‖f - coarseCondExp μ W hWm f‖ ^ 2 = ‖f‖ ^ 2 := by
  let C := coarseCondExp μ W hWm
  have hidem : C (C f) = C f :=
    congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T f) (coarseCondExp_idem μ W hWm hdisj hpos)
  have horth : ⟪C f, f - C f⟫_ℂ = 0 := by
    rw [inner_sub_right, ← inner_coarseCondExp μ W hWm (C f) f, hidem, sub_self]
  have horth' : ⟪f - C f, C f⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hsum : C f + (f - C f) = f := add_sub_cancel (C f) f
  have hsq : ‖C f + (f - C f)‖ ^ 2 = ‖C f‖ ^ 2 + ‖f - C f‖ ^ 2 := by
    rw [← re_inner_self_l2, ← re_inner_self_l2, ← re_inner_self_l2,
      inner_add_left, inner_add_right, inner_add_right, horth, horth', add_zero, zero_add,
      Complex.add_re]
  rw [hsum] at hsq
  exact hsq.symm

/-- Contraction `‖𝒞 f‖ ≤ ‖f‖` and `‖(1 - 𝒞) f‖ ≤ ‖f‖` of the orthogonal projection `𝒞`. -/
theorem norm_coarseCondExp_le (hdisj : Pairwise (Function.onFun Disjoint W))
    (hpos : ∀ a, 0 < μ.real (W a)) (f : Lp ℂ 2 μ) :
    ‖coarseCondExp μ W hWm f‖ ≤ ‖f‖ ∧ ‖f - coarseCondExp μ W hWm f‖ ≤ ‖f‖ := by
  have hpy := norm_coarseCondExp_sq_add_norm_sub_sq μ W hWm hdisj hpos f
  refine ⟨?_, ?_⟩
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖f - coarseCondExp μ W hWm f‖]) (norm_nonneg f)
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖coarseCondExp μ W hWm f‖]) (norm_nonneg f)

/-- **Coarse transition-block criterion (Eq. 103)**: block `j` is an interwell transition block
at tolerance `δ` if `‖(1 - 𝒞) ∘L Π_j‖ ≤ δ ‖Π_j‖`. -/
def IsTransitionBlock (Wwin : RPWindow α μ) (C : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (j : Fin Wwin.numBlocks) (δ : ℝ) : Prop :=
  ‖(1 - C).comp (Wwin.proj j)‖ ≤ δ * ‖Wwin.proj j‖

theorem isTransitionBlock_def (Wwin : RPWindow α μ) (C : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (j : Fin Wwin.numBlocks) (δ : ℝ) :
    IsTransitionBlock μ Wwin C j δ = (‖(1 - C).comp (Wwin.proj j)‖ ≤ δ * ‖Wwin.proj j‖) := by
  rw [IsTransitionBlock]

/-- Simple eigenfunction transition criterion (Eq. 104 / 119): `‖(1 - 𝒞) ψ‖ ≤ δ ‖ψ‖` whenever
`ψ ∈ Ran Π_j` and `IsTransitionBlock μ Wwin 𝒞 j δ`. -/
theorem norm_sub_coarseCondExp_le_of_isTransitionBlock {Wwin : RPWindow α μ}
    {C : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {j : Fin Wwin.numBlocks} {δ : ℝ}
    (htr : IsTransitionBlock μ Wwin C j δ) {ψ : Lp ℂ 2 μ} (hψ : Wwin.proj j ψ = ψ) :
    ‖ψ - C ψ‖ ≤ δ * ‖Wwin.proj j‖ * ‖ψ‖ := by
  calc ‖ψ - C ψ‖ = ‖((1 - C).comp (Wwin.proj j)) ψ‖ := by
        rw [ContinuousLinearMap.comp_apply, hψ, _root_.sub_apply, one_apply_eq_self]
    _ ≤ ‖(1 - C).comp (Wwin.proj j)‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (δ * ‖Wwin.proj j‖) * ‖ψ‖ := mul_le_mul_of_nonneg_right htr (norm_nonneg ψ)

/-- Exact piecewise-constant observables `ψ = ℐ v` lie in `Ker (1 - 𝒞)` (Eq. 119 limit). -/
theorem coarseCondExp_coarseLift (hdisj : Pairwise (Function.onFun Disjoint W))
    (hpos : ∀ a, 0 < μ.real (W a)) (v : Fin M → ℂ) :
    coarseCondExp μ W hWm (coarseLift μ W hWm v) = coarseLift μ W hWm v := by
  rw [coarseCondExp_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (f := coarseLift μ W hWm),
    coarseProj_comp_coarseLift μ W hWm hdisj hpos, ContinuousLinearMap.id_apply]

/-- **Projected semigroup approximation transfer (Eqs. 111--113)**: approximating
`𝒫 P_t ℐ ≈ Q_t` within `ε` controls `‖𝒞 P_t (ℐ v) - ℐ (Q_t v)‖`. -/
theorem norm_coarseCondExp_op_coarseLift_sub_le (P_t : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (Q_t : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) {ε : ℝ}
    (happrox : ‖(coarseProj μ W hWm).comp (P_t.comp (coarseLift μ W hWm)) - Q_t‖ ≤ ε)
    (v : Fin M → ℂ) :
    ‖coarseCondExp μ W hWm (P_t (coarseLift μ W hWm v)) - coarseLift μ W hWm (Q_t v)‖ ≤
      ‖coarseLift μ W hWm‖ * ε * ‖v‖ := by
  let D := (coarseProj μ W hWm).comp (P_t.comp (coarseLift μ W hWm)) - Q_t
  have heq : coarseCondExp μ W hWm (P_t (coarseLift μ W hWm v)) - coarseLift μ W hWm (Q_t v) =
      coarseLift μ W hWm (D v) := by
    simp only [D, coarseCondExp_def, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_sub]
  rw [heq]
  calc ‖coarseLift μ W hWm (D v)‖
      ≤ ‖coarseLift μ W hWm‖ * ‖D v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖coarseLift μ W hWm‖ * (‖D‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖coarseLift μ W hWm‖ * (ε * ‖v‖) := by gcongr
    _ = ‖coarseLift μ W hWm‖ * ε * ‖v‖ := by ring

/-- **Projected semigroup approximation on the coarse subspace (Eq. 113)**:
`‖𝒞 P_t 𝒞 - ℐ Q_t 𝒫‖ ≤ ‖ℐ‖ ε ‖𝒫‖` whenever `‖𝒫 P_t ℐ - Q_t‖ ≤ ε`. -/
theorem norm_coarseCondExp_comp_sub_le (P_t : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (Q_t : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) {ε : ℝ}
    (happrox : ‖(coarseProj μ W hWm).comp (P_t.comp (coarseLift μ W hWm)) - Q_t‖ ≤ ε) :
    ‖(coarseCondExp μ W hWm).comp (P_t.comp (coarseCondExp μ W hWm)) -
        (coarseLift μ W hWm).comp (Q_t.comp (coarseProj μ W hWm))‖ ≤
      ‖coarseLift μ W hWm‖ * ε * ‖coarseProj μ W hWm‖ := by
  let D := (coarseProj μ W hWm).comp (P_t.comp (coarseLift μ W hWm)) - Q_t
  have heq : (coarseCondExp μ W hWm).comp (P_t.comp (coarseCondExp μ W hWm)) -
      (coarseLift μ W hWm).comp (Q_t.comp (coarseProj μ W hWm)) =
      (coarseLift μ W hWm).comp (D.comp (coarseProj μ W hWm)) := by
    ext1 f
    simp only [D, coarseCondExp_def, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_sub]
  rw [heq]
  calc ‖(coarseLift μ W hWm).comp (D.comp (coarseProj μ W hWm))‖
      ≤ ‖coarseLift μ W hWm‖ * ‖D.comp (coarseProj μ W hWm)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖coarseLift μ W hWm‖ * (‖D‖ * ‖coarseProj μ W hWm‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖coarseLift μ W hWm‖ * (ε * ‖coarseProj μ W hWm‖) := by gcongr
    _ = ‖coarseLift μ W hWm‖ * ε * ‖coarseProj μ W hWm‖ := by ring

/-- **Lifted transition-mode projected semigroup bound (Eqs. 116--117)**:
if `v` is an eigenvector of `Q` with eigenvalue `ζ` and `‖𝒫 P_t ℐ - exp(t Q)‖ ≤ ε`, then
`‖𝒞 P_t (ℐ v) - exp(t ζ) (ℐ v)‖ ≤ ‖ℐ‖ ε ‖v‖`. -/
theorem norm_coarseCondExp_op_coarseLift_eigenvector_le (P_t : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (Q : Matrix (Fin M) (Fin M) ℝ) {v : Fin M → ℂ} {ζ : ℂ}
    (heig : (Q.map Complex.ofReal).mulVec v = ζ • v) (t : ℝ)
    (Q_t : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ))
    (hQt : ∀ w, Q_t w = ((NormedSpace.exp (t • Q)).map Complex.ofReal).mulVec w)
    {ε : ℝ} (happrox : ‖(coarseProj μ W hWm).comp (P_t.comp (coarseLift μ W hWm)) - Q_t‖ ≤ ε) :
    ‖coarseCondExp μ W hWm (P_t (coarseLift μ W hWm v)) -
        Complex.exp ((t : ℂ) * ζ) • coarseLift μ W hWm v‖ ≤
      ‖coarseLift μ W hWm‖ * ε * ‖v‖ := by
  have hsub : Complex.exp ((t : ℂ) * ζ) • coarseLift μ W hWm v = coarseLift μ W hWm (Q_t v) := by
    rw [hQt v, exp_smul_mulVec_of_complex_eigenvector Q heig t, map_smul]
  rw [hsub]
  exact norm_coarseCondExp_op_coarseLift_sub_le μ W hWm P_t Q_t happrox v

/-- **In-well deformation bound (Eqs. 118--119)**: if `ψ = ℐ v + χ_in`, then
`(I - 𝒞) ψ = (I - 𝒞) χ_in` and `‖ψ - 𝒞 ψ‖ ≤ ‖χ_in‖`. -/
theorem norm_sub_coarseCondExp_inwell_le (hdisj : Pairwise (Function.onFun Disjoint W))
    (hpos : ∀ a, 0 < μ.real (W a)) (v : Fin M → ℂ) (χ_in ψ : Lp ℂ 2 μ)
    (hψ : ψ = coarseLift μ W hWm v + χ_in) :
    ψ - coarseCondExp μ W hWm ψ = χ_in - coarseCondExp μ W hWm χ_in ∧
      ‖ψ - coarseCondExp μ W hWm ψ‖ ≤ ‖χ_in‖ := by
  have h1 : ψ - coarseCondExp μ W hWm ψ = χ_in - coarseCondExp μ W hWm χ_in := by
    rw [hψ, map_add, coarseCondExp_coarseLift μ W hWm hdisj hpos]
    abel
  refine ⟨h1, ?_⟩
  rw [h1]
  exact (norm_coarseCondExp_le μ W hWm hdisj hpos χ_in).2

end CoarseProjectionAndSubspace

section ReducedTransitionGenerator

variable {ι : Type*} [Fintype ι]

/-- **Committor-weighted exit destination probability** `p_{ab} = ∫ q_b dω_a` (Eq. 106). -/
def exitDestProb {E : Type*} [MeasurableSpace E] (ω : Measure E) (q : E → ℝ) : ℝ :=
  ∫ y, q y ∂ω

theorem exitDestProb_def {E : Type*} [MeasurableSpace E] (ω : Measure E) (q : E → ℝ) :
    exitDestProb ω q = ∫ y, q y ∂ω := by
  rw [exitDestProb]

theorem exitDestProb_bounds {E : Type*} [MeasurableSpace E] (ω : Measure E)
    [IsProbabilityMeasure ω] {q : E → ℝ} (hq_int : Integrable q ω)
    (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1) :
    0 ≤ exitDestProb ω q ∧ exitDestProb ω q ≤ 1 := by
  rw [exitDestProb_def]
  refine ⟨integral_nonneg hq0, ?_⟩
  calc ∫ y, q y ∂ω ≤ ∫ _, (1 : ℝ) ∂ω :=
        integral_mono hq_int (integrable_const 1) hq1
    _ = 1 := by simp

theorem sum_exitDestProb_erase_le_one [DecidableEq ι] {E : Type*} [MeasurableSpace E]
    (ω : Measure E) [IsProbabilityMeasure ω] (q : ι → E → ℝ) (a : ι)
    (hq_int : ∀ b, Integrable (q b) ω)
    (hsum : ∀ y, ∑ b ∈ Finset.univ.erase a, q b y ≤ 1) :
    ∑ b ∈ Finset.univ.erase a, exitDestProb ω (q b) ≤ 1 := by
  simp_rw [exitDestProb_def]
  rw [← integral_finsetSum _ fun b _ ↦ hq_int b]
  calc ∫ y, ∑ b ∈ Finset.univ.erase a, q b y ∂ω ≤ ∫ _, (1 : ℝ) ∂ω :=
        integral_mono (integrable_finsetSum _ fun b _ ↦ hq_int b) (integrable_const 1) hsum
    _ = 1 := by simp

/-- **Reduced finite-state transition generator** `Q` with off-diagonal rates `q_{ab} = κ_a p_{ab}`
and zero row sums via `ProbabilityTheory.jumpRateMatrix` (Eqs. 107--108). -/
def reducedTransitionMatrix (κ : ι → ℝ) (p : ι → ι → ℝ) : Matrix ι ι ℝ :=
  ProbabilityTheory.jumpRateMatrix fun a b ↦ κ a * p a b

theorem reducedTransitionMatrix_def (κ : ι → ℝ) (p : ι → ι → ℝ) :
    reducedTransitionMatrix κ p = ProbabilityTheory.jumpRateMatrix fun a b ↦ κ a * p a b := by
  rw [reducedTransitionMatrix]

theorem reducedTransitionMatrix_of_ne (κ : ι → ℝ) (p : ι → ι → ℝ) {a b : ι} (hab : a ≠ b) :
    reducedTransitionMatrix κ p a b = κ a * p a b := by
  rw [reducedTransitionMatrix_def]
  exact ProbabilityTheory.jumpRateMatrix_of_ne (fun x y ↦ κ x * p x y) hab

theorem reducedTransitionMatrix_diag [DecidableEq ι] (κ : ι → ℝ) (p : ι → ι → ℝ) (a : ι) :
    reducedTransitionMatrix κ p a a = -∑ b ∈ Finset.univ.erase a, κ a * p a b := by
  rw [reducedTransitionMatrix_def]
  exact ProbabilityTheory.jumpRateMatrix_diag (fun x y ↦ κ x * p x y) a

/-- Total successful transition rate `κ_{tr,a} = ∑_{b ≠ a} q_{ab}` (Eq. 110). -/
def totalTransitionRate [DecidableEq ι] (κ : ι → ℝ) (p : ι → ι → ℝ) (a : ι) : ℝ :=
  ∑ b ∈ Finset.univ.erase a, κ a * p a b

theorem totalTransitionRate_def [DecidableEq ι] (κ : ι → ℝ) (p : ι → ι → ℝ) (a : ι) :
    totalTransitionRate κ p a = ∑ b ∈ Finset.univ.erase a, κ a * p a b := by
  rw [totalTransitionRate]

theorem totalTransitionRate_eq_neg_diag [DecidableEq ι] (κ : ι → ℝ) (p : ι → ι → ℝ) (a : ι) :
    totalTransitionRate κ p a = -reducedTransitionMatrix κ p a a := by
  rw [totalTransitionRate_def, reducedTransitionMatrix_diag, neg_neg]

theorem isMarkovGenerator_reducedTransitionMatrix {κ : ι → ℝ} {p : ι → ι → ℝ}
    (hκ : ∀ a, 0 ≤ κ a) (hp : ∀ a b, a ≠ b → 0 ≤ p a b) :
    (reducedTransitionMatrix κ p).IsMarkovGenerator := by
  rw [reducedTransitionMatrix_def, Matrix.isMarkovGenerator_jumpRateMatrix_iff,
    ProbabilityTheory.hasNonnegOffDiag_iff]
  exact fun a b hab ↦ mul_nonneg (hκ a) (hp a b hab)

/-- Backward generator action `(Q h)_a = ∑_{b ≠ a} κ_a p_{ab} (h_b - h_a)` (Eq. 109). -/
theorem reducedTransitionMatrix_mulVec_apply [DecidableEq ι] (κ : ι → ℝ) (p : ι → ι → ℝ)
    (h : ι → ℝ) (a : ι) :
    (reducedTransitionMatrix κ p).mulVec h a =
      ∑ b ∈ Finset.univ.erase a, (κ a * p a b) * (h b - h a) := by
  rw [reducedTransitionMatrix_def, ProbabilityTheory.jumpRateMatrix_mulVec_apply,
    ProbabilityTheory.jumpGenerator_eq_sum_erase]

/-- Zero eigenvalue and constant stationary right eigenvector for any Markov generator `Q`
(Eq. 112). -/
theorem map_ofReal_mulVec_const_one {Q : Matrix ι ι ℝ} (hQ : Q.IsMarkovGenerator) :
    (Q.map Complex.ofReal).mulVec (fun _ ↦ (1 : ℂ)) = (0 : ℂ) • (fun _ ↦ (1 : ℂ)) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  norm_cast
  exact hQ.row_sum a

/-- **Geršgorin spectral half-plane localization for Markov generators (Eq. 112)**:
every eigenvalue `ζ : ℂ` of `Q.map Complex.ofReal` has `ζ.re ≤ 0`. -/
theorem re_le_zero_of_mulVec_eq_smul {Q : Matrix ι ι ℝ} (hQ : Q.IsMarkovGenerator)
    {v : ι → ℂ} (hv : v ≠ 0) {ζ : ℂ} (heig : (Q.map Complex.ofReal).mulVec v = ζ • v) :
    ζ.re ≤ 0 := by
  classical
  let QC := Q.map Complex.ofReal
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul (A := QC) heig hv
  rw [Matrix.mem_gershgorinRowDisk_iff, Matrix.offDiagRowSum_def] at hi
  have hoff : (∑ j ∈ Finset.univ.erase i, ‖QC i j‖) = -Q i i := by
    have h1 : (∑ j ∈ Finset.univ.erase i, ‖QC i j‖) = ∑ j ∈ Finset.univ.erase i, Q i j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        change ‖(Q i j : ℂ)‖ = Q i j
        rw [Complex.norm_real, Real.norm_of_nonneg (hQ.offDiag hij)]
    have hsum : Q i i + ∑ j ∈ Finset.univ.erase i, Q i j = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hQ.row_sum i
    linarith
  have hre : ζ.re - Q i i ≤ ‖ζ - QC i i‖ := by
    have := Complex.re_le_norm (ζ - QC i i)
    simpa [QC, Complex.sub_re, Complex.ofReal_re] using this
  linarith

theorem re_le_zero_of_hasEigenvalue [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsMarkovGenerator)
    {ζ : ℂ} (hζ : Module.End.HasEigenvalue (Matrix.toLin' (Q.map Complex.ofReal)) ζ) :
    ζ.re ≤ 0 := by
  obtain ⟨v, hv_eig, hv_ne⟩ := hζ.exists_hasEigenvector
  exact re_le_zero_of_mulVec_eq_smul hQ hv_ne (Module.End.mem_eigenspace_iff.mp hv_eig)

/-- Stochasticity of the reduced transition semigroup `exp (t • Q)` (`0 ≤ t`) (Eq. 111). -/
theorem isStochasticMatrix_exp_reducedTransitionMatrix [DecidableEq ι] {κ : ι → ℝ}
    {p : ι → ι → ℝ} (hκ : ∀ a, 0 ≤ κ a) (hp : ∀ a b, a ≠ b → 0 ≤ p a b) {t : ℝ}
    (ht : 0 ≤ t) :
    ProbabilityTheory.IsStochasticMatrix
      (NormedSpace.exp (t • reducedTransitionMatrix κ p)) :=
  Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_reducedTransitionMatrix hκ hp) ht

/-- **Infinitesimal label generator limit (Eq. 110 / TeX line 1708)**: for the Markov semigroup
`exp (t • Q)`, the right-derivative of `(exp (t • Q) h)_a` at `t = 0+` equals `(Q h)_a`. -/
theorem tendsto_exp_smul_sub_div_right [DecidableEq ι] (Q : Matrix ι ι ℝ) (h : ι → ℝ) (a : ι) :
    Tendsto (fun t : ℝ ↦ ((NormedSpace.exp (t • Q)).mulVec h a - h a) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (Q.mulVec h a)) := by
  have hd : HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • Q)).mulVec h a) (Q.mulVec h a) 0 := by
    change HasDerivAt (fun u : ℝ ↦ ∑ j : ι, NormedSpace.exp (u • Q) a j * h j)
      (∑ j : ι, Q a j * h j) 0
    exact HasDerivAt.fun_sum fun j _ ↦ (Matrix.hasDerivAt_exp_smul_apply_zero Q a j).mul_const (h j)
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  refine hsl.congr' (Eventually.of_forall fun t ↦ ?_)
  simp [slope_def_field, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- **Committed metastable label expectation under QSD `P_a` (Eq. 110 / TeX line 1708)**:
for a trajectory initialized under QSD `ν_{ε,a}` (`P_a`) with exit time `τ` and exit location
`X_exit`, keeps value `h a` prior to exit (`t < τ`) and evaluates the committor-committed
weighted label `∑ b, q_b(X_exit) h_b` upon exit (`τ ≤ t`). -/
def labelExpectation {E Ω : Type*} [MeasurableSpace Ω] (P_a : Measure Ω)
    (τ : Ω → ℝ≥0∞) (X_exit : Ω → E) (q : ι → E → ℝ) (h : ι → ℝ) (a : ι) (t : ℝ) : ℝ :=
  ∫ ω, (if ENNReal.ofReal t < τ ω then h a else ∑ b : ι, q b (X_exit ω) * h b) ∂P_a

theorem labelExpectation_def {E Ω : Type*} [MeasurableSpace Ω] (P_a : Measure Ω)
    (τ : Ω → ℝ≥0∞) (X_exit : Ω → E) (q : ι → E → ℝ) (h : ι → ℝ) (a : ι) (t : ℝ) :
    labelExpectation P_a τ X_exit q h a t =
      ∫ ω, (if ENNReal.ofReal t < τ ω then h a else ∑ b : ι, q b (X_exit ω) * h b) ∂P_a := by
  rw [labelExpectation]

/-- **Reduced label-expectation generator limit (TeX line 1708)**:
under QSD exponential survival `P_a(t < τ) = exp(-κ_a t)` (`eq:qsd_escape_exponential`) and
conditional exit commitment converging to `ω_a` (`eq:qsd_exit_distribution`,
`eq:exit_destination_probability_committor`), `(𝔼_{ν_{ε,a}}[h_{ℓ(X_t)}] - h_a) / t` converges
as `t ↓ 0` to `∑_{b ≠ a} κ_a p_{ab} (h_b - h_a)`. -/
theorem tendsto_labelExpectation_sub_div_right [DecidableEq ι] {E Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω] (P_a : Measure Ω) [IsProbabilityMeasure P_a]
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ) (X_exit : Ω → E) (hX_meas : Measurable X_exit)
    (ω_a : Measure E) (q : ι → E → ℝ) (hq_meas : ∀ b, Measurable (q b))
    (hq_nn : ∀ b y, 0 ≤ q b y) (hq_sum : ∀ y, ∑ b : ι, q b y = 1)
    (h : ι → ℝ) (a : ι) {κa : ℝ} (hκa : 0 ≤ κa)
    (hsurv : ∀ t ≥ 0, P_a.real {ω | ENNReal.ofReal t < τ ω} = Real.exp (-κa * t))
    (hexit : 0 < κa → ∀ b : ι, b ≠ a →
      Tendsto (fun t : ℝ ↦
        ∫ y, q b y ∂(Measure.map X_exit (P_a[|{ω | τ ω ≤ ENNReal.ofReal t}])))
        (𝓝[>] (0 : ℝ)) (𝓝 (exitDestProb ω_a (q b)))) :
    Tendsto (fun t : ℝ ↦ (labelExpectation P_a τ X_exit q h a t - h a) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ b ∈ Finset.univ.erase a, (κa * exitDestProb ω_a (q b)) * (h b - h a))) := by
  let S (t : ℝ) : Set Ω := {ω | τ ω ≤ ENNReal.ofReal t}
  have hS_meas (t : ℝ) : MeasurableSet (S t) := measurableSet_Iic.preimage hτ
  have hq_le_one (b : ι) (y : E) : q b y ≤ 1 := by
    calc q b y ≤ ∑ c : ι, q c y :=
          Finset.single_le_sum (fun c _ ↦ hq_nn c y) (Finset.mem_univ b)
      _ = 1 := hq_sum y
  have hqX_int (b : ι) : Integrable (fun ω ↦ q b (X_exit ω)) P_a :=
    Integrable.of_bound ((hq_meas b).comp hX_meas).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hq_nn b _)]; exact hq_le_one b _)
  have hf_int (t : ℝ) : Integrable
      (fun ω ↦ if ENNReal.ofReal t < τ ω then h a else ∑ b : ι, q b (X_exit ω) * h b) P_a := by
    have hm : Measurable (fun ω ↦
        if ENNReal.ofReal t < τ ω then h a else ∑ b : ι, q b (X_exit ω) * h b) :=
      Measurable.ite (measurableSet_Ioi.preimage hτ) measurable_const
        (Finset.measurable_sum _ fun b _ ↦ ((hq_meas b).comp hX_meas).mul_const _)
    refine Integrable.of_bound hm.aestronglyMeasurable (|h a| + ∑ b : ι, |h b|)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ ↦ abs_nonneg _)
    · calc |∑ b : ι, q b (X_exit ω) * h b|
          ≤ ∑ b : ι, |q b (X_exit ω) * h b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b : ι, |h b| := Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul, abs_of_nonneg (hq_nn b _)]
            exact mul_le_of_le_one_left (abs_nonneg _) (hq_le_one b _)
        _ ≤ |h a| + ∑ b : ι, |h b| := le_add_of_nonneg_left (abs_nonneg _)
  have hdiff_eq (t : ℝ) : labelExpectation P_a τ X_exit q h a t - h a =
      ∑ b ∈ Finset.univ.erase a, (∫ ω in S t, q b (X_exit ω) ∂P_a) * (h b - h a) := by
    have hsub :
        (∫ ω, (if ENNReal.ofReal t < τ ω then h a else ∑ b : ι, q b (X_exit ω) * h b) ∂P_a) -
          h a =
        ∫ ω, ((if ENNReal.ofReal t < τ ω then h a else ∑ b : ι, q b (X_exit ω) * h b) -
          h a) ∂P_a := by
      rw [integral_sub (hf_int t) (integrable_const (h a)), integral_const, probReal_univ, one_smul]
    rw [labelExpectation_def, hsub]
    have hpt : (fun ω ↦ (if ENNReal.ofReal t < τ ω then h a else
          ∑ b : ι, q b (X_exit ω) * h b) - h a) =
        (S t).indicator (fun ω ↦ ∑ b ∈ Finset.univ.erase a, q b (X_exit ω) * (h b - h a)) := by
      ext ω
      by_cases hω : ENNReal.ofReal t < τ ω
      · have hnot : ω ∉ S t := not_le.mpr hω
        simp [hω, hnot]
      · have hmem : ω ∈ S t := le_of_not_gt hω
        simp only [hω, ↓reduceIte]
        rw [Set.indicator_of_mem hmem, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hqa : q a (X_exit ω) = 1 - ∑ b ∈ Finset.univ.erase a, q b (X_exit ω) := by
          have hs := hq_sum (X_exit ω)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hs
          linarith
        rw [hqa]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
    rw [hpt, MeasureTheory.integral_indicator (hS_meas t),
      integral_finsetSum _ fun b _ ↦ ((hqX_int b).integrableOn).mul_const (h b - h a)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact integral_mul_const _ _
  have hS_real (t : ℝ) (ht : 0 ≤ t) : P_a.real (S t) = 1 - Real.exp (-κa * t) := by
    have hcompl : (S t)ᶜ = {ω | ENNReal.ofReal t < τ ω} := by
      ext ω; simp [S, not_le]
    have hm_compl : MeasurableSet {ω | ENNReal.ofReal t < τ ω} := measurableSet_Ioi.preimage hτ
    have hmc := measureReal_compl (μ := P_a) (hS_meas t)
    rw [probReal_univ, hcompl] at hmc
    linarith [hsurv t ht]
  rcases hκa.eq_or_lt with rfl | hκ_pos
  · have h_zero_sum : (∑ b ∈ Finset.univ.erase a,
        ((0 : ℝ) * exitDestProb ω_a (q b)) * (h b - h a)) = 0 := by
      simp
    rw [h_zero_sum]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hPr0 : P_a.real (S t) = 0 := by simpa using hS_real t ht.le
    have hP0 : P_a (S t) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hPr0 |>.resolve_right (measure_ne_top _ _)
    have hsub0 : labelExpectation P_a τ X_exit q h a t - h a = 0 := by
      rw [hdiff_eq t]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Measure.restrict_eq_zero.mpr hP0, integral_zero_measure, zero_mul]
    rw [hsub0, zero_div]
  · have hd_exp : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-κa * t)) κa 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ -κa * t) (-κa) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-κa)
      simpa using (hl.exp.const_sub 1)
    have ht_exp : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-κa * t)) / t) (𝓝[>] (0 : ℝ)) (𝓝 κa) := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_exp).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      refine hsl.congr' (Eventually.of_forall fun t ↦ ?_)
      simp [slope_def_field]
    have ht_term : ∀ b ∈ Finset.univ.erase a,
        Tendsto (fun t : ℝ ↦ ((∫ ω in S t, q b (X_exit ω) ∂P_a) / t) * (h b - h a))
          (𝓝[>] (0 : ℝ)) (𝓝 ((κa * exitDestProb ω_a (q b)) * (h b - h a))) := by
      intro b hb
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      have hprod := (ht_exp.mul (hexit hκ_pos b hba)).mul_const (h b - h a)
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hprob_pos : 0 < 1 - Real.exp (-κa * t) := by
        have hneg : -κa * t < 0 := by nlinarith
        linarith [Real.exp_lt_one_iff.mpr hneg]
      have hPr_eq : P_a.real (S t) = 1 - Real.exp (-κa * t) := hS_real t ht.le
      have hP_ne0 : P_a (S t) ≠ 0 := by
        intro h0
        have : P_a.real (S t) = 0 := by simp [Measure.real_def, h0]
        linarith
      have hP_netop : P_a (S t) ≠ ⊤ := measure_ne_top _ _
      have hmap_eq : (∫ y, q b y ∂(Measure.map X_exit (P_a[|S t]))) =
          (P_a.real (S t))⁻¹ * ∫ ω in S t, q b (X_exit ω) ∂P_a := by
        rw [integral_map hX_meas.aemeasurable (hq_meas b).aestronglyMeasurable,
          ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
          Measure.real_def]
      rw [hmap_eq, ← hPr_eq]
      have hPr_ne0 : P_a.real (S t) ≠ 0 := (hPr_eq ▸ hprob_pos).ne'
      field_simp [hPr_ne0, ht.ne']
    have hsum := tendsto_finsetSum (Finset.univ.erase a) ht_term
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [hdiff_eq t, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring

/-- **Complex lag-`τ` matrix exponential resonance recovery (Eq. 117)**:
if `v ≠ 0` is a complex eigenvector of `Q.map Complex.ofReal` with eigenvalue `ζ` and
`T_τ = (exp (τ • Q)).map Complex.ofReal` satisfies `T_τ v = ρ • v` (`τ > 0`), then
`ρ = exp (τ ζ)`, `‖ρ‖ ≤ 1`, and on the principal branch `-π < τ Im ζ ≤ π`, `τ⁻¹ log ρ = ζ`. -/
theorem lagMatrix_eigenvector_resonance_recovery [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsMarkovGenerator) {v : ι → ℂ} (hv : v ≠ 0) {ζ ρ : ℂ}
    (heig : (Q.map Complex.ofReal).mulVec v = ζ • v) {τ : ℝ} (hτ : 0 < τ)
    (hT : ((NormedSpace.exp (τ • Q)).map Complex.ofReal).mulVec v = ρ • v) :
    ρ = Complex.exp ((τ : ℂ) * ζ) ∧ ‖ρ‖ ≤ 1 ∧
      (-Real.pi < τ * ζ.im ∧ τ * ζ.im ≤ Real.pi → (τ : ℂ)⁻¹ * Complex.log ρ = ζ) := by
  have hE := exp_smul_mulVec_of_complex_eigenvector Q heig τ
  rw [hT] at hE
  have hvi : ∃ i : ι, v i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hv (funext hnone)
  obtain ⟨i, hi⟩ := hvi
  have hpt := congrArg (fun w : ι → ℂ ↦ w i) hE
  simp only [Pi.smul_apply, smul_eq_mul] at hpt
  have hρ : ρ = Complex.exp ((τ : ℂ) * ζ) := mul_right_cancel₀ hi hpt
  have hre : ζ.re ≤ 0 := re_le_zero_of_mulVec_eq_smul hQ hv heig
  have hnorm : ‖ρ‖ ≤ 1 := by
    rw [hρ, Complex.norm_exp, show ((τ : ℂ) * ζ).re = τ * ζ.re by simp [Complex.mul_re]]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hτ.le hre)
  refine ⟨hρ, hnorm, fun hbr ↦ ?_⟩
  have him : ((τ : ℂ) * ζ).im = τ * ζ.im := by simp [Complex.mul_im]
  rw [hρ, Complex.log_exp (him ▸ hbr.1) (him ▸ hbr.2),
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hτ.ne')]

/-- Specialization of `lagMatrix_eigenvector_resonance_recovery` to `reducedTransitionMatrix κ p`.
-/
theorem lagMatrix_reducedTransition_resonance_recovery [DecidableEq ι] {κ : ι → ℝ}
    {p : ι → ι → ℝ} (hκ : ∀ a, 0 ≤ κ a) (hp : ∀ a b, a ≠ b → 0 ≤ p a b) {v : ι → ℂ} (hv : v ≠ 0)
    {ζ ρ : ℂ} (heig : ((reducedTransitionMatrix κ p).map Complex.ofReal).mulVec v = ζ • v)
    {τ : ℝ} (hτ : 0 < τ)
    (hT : ((NormedSpace.exp (τ • reducedTransitionMatrix κ p)).map Complex.ofReal).mulVec v =
      ρ • v) :
    ρ = Complex.exp ((τ : ℂ) * ζ) ∧ ‖ρ‖ ≤ 1 ∧
      (-Real.pi < τ * ζ.im ∧ τ * ζ.im ≤ Real.pi → (τ : ℂ)⁻¹ * Complex.log ρ = ζ) :=
  lagMatrix_eigenvector_resonance_recovery (isMarkovGenerator_reducedTransitionMatrix hκ hp)
    hv heig hτ hT

end ReducedTransitionGenerator

section FreidlinWentzellMultiChannel

/-- **Multi-channel Freidlin--Wentzell rate sum** `∑_m Γ_m exp (-ΔV_m / σ²)` (Eqs. 119--120). -/
def fwMultiChannelRate {K : ℕ} (Γ ΔV : Fin K → ℝ) (σ : ℝ) : ℝ :=
  ∑ m : Fin K, Γ m * Real.exp (-ΔV m / σ ^ 2)

theorem fwMultiChannelRate_def {K : ℕ} (Γ ΔV : Fin K → ℝ) (σ : ℝ) :
    fwMultiChannelRate Γ ΔV σ = ∑ m : Fin K, Γ m * Real.exp (-ΔV m / σ ^ 2) := by
  rw [fwMultiChannelRate]

/-- **Minimal-barrier channel dominance (Eqs. 119--120)**:
if all channels in a subset `S` share minimal barrier `ΔV_min` with nonzero net prefactor
`∑_{m ∈ S} Γ_m ≠ 0` (which in particular forces `S.Nonempty`) and every `m ∉ S` has strictly larger
barrier `ΔV_min < ΔV_m`, then
`fwMultiChannelRate Γ ΔV σ ~ (∑_{m ∈ S} Γ_m) * exp (-ΔV_min / σ²)` as `σ → 0+`. -/
theorem fwMultiChannelRate_isEquivalent {K : ℕ} (Γ ΔV : Fin K → ℝ) (S : Finset (Fin K))
    (ΔV_min : ℝ) (hmin : ∀ m ∈ S, ΔV m = ΔV_min)
    (hgap : ∀ m, m ∉ S → ΔV_min < ΔV m) (hΓ : (∑ m ∈ S, Γ m) ≠ 0) :
    fwMultiChannelRate Γ ΔV ~[𝓝[>] (0 : ℝ)]
      fun σ ↦ (∑ m ∈ S, Γ m) * Real.exp (-ΔV_min / σ ^ 2) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one
    (eventually_mem_nhdsWithin.mono fun σ _ ↦ mul_ne_zero hΓ (Real.exp_pos _).ne')).mpr ?_
  have hratio_eq : ∀ σ : ℝ, σ ≠ 0 →
      fwMultiChannelRate Γ ΔV σ / ((∑ m ∈ S, Γ m) * Real.exp (-ΔV_min / σ ^ 2)) =
        1 + (∑ m ∈ Finset.univ \ S, Γ m * Real.exp (-(ΔV m - ΔV_min) / σ ^ 2)) /
          (∑ m ∈ S, Γ m) := fun σ _ ↦ by
    rw [fwMultiChannelRate_def, ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hS : (∑ m ∈ S, Γ m * Real.exp (-ΔV m / σ ^ 2)) =
        (∑ m ∈ S, Γ m) * Real.exp (-ΔV_min / σ ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [hmin m hm]
    have hdiff : (∑ m ∈ Finset.univ \ S, Γ m * Real.exp (-ΔV m / σ ^ 2)) =
        (∑ m ∈ Finset.univ \ S, Γ m * Real.exp (-(ΔV m - ΔV_min) / σ ^ 2)) *
          Real.exp (-ΔV_min / σ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hS, hdiff, add_div, div_self (mul_ne_zero hΓ (Real.exp_pos _).ne'),
      mul_div_mul_right _ _ (Real.exp_pos _).ne', add_comm]
  have hinv_sq : Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by norm_num),
        eventually_mem_nhdsWithin.mono fun _ (hσ : 0 < _) ↦ sq_pos_of_pos hσ⟩)
  have htail : Tendsto (fun σ : ℝ ↦
      ∑ m ∈ Finset.univ \ S, Γ m * Real.exp (-(ΔV m - ΔV_min) / σ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hterm : ∀ m ∈ Finset.univ \ S, Tendsto (fun σ : ℝ ↦
        Γ m * Real.exp (-(ΔV m - ΔV_min) / σ ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun m hm ↦ by
      have hmS : m ∉ S := (Finset.mem_sdiff.mp hm).2
      have hd : 0 < ΔV m - ΔV_min := sub_pos.mpr (hgap m hmS)
      have harg : Tendsto (fun σ : ℝ ↦ -(ΔV m - ΔV_min) / σ ^ 2) (𝓝[>] (0 : ℝ)) atBot := by
        rw [Filter.tendsto_atBot]
        intro B
        filter_upwards [hinv_sq.eventually_ge_atTop ((-B) / (ΔV m - ΔV_min))] with σ hσ
        rw [div_eq_mul_inv, neg_mul, neg_le]
        exact ((div_le_iff₀ hd).mp hσ).trans_eq (mul_comm _ _)
      have hexp : Tendsto (fun σ : ℝ ↦ Real.exp (-(ΔV m - ΔV_min) / σ ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := Real.tendsto_exp_atBot.comp harg
      simpa using (tendsto_const_nhds (x := Γ m)).mul hexp
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ \ S) hterm
  have hlim : Tendsto (fun σ : ℝ ↦
      1 + (∑ m ∈ Finset.univ \ S, Γ m * Real.exp (-(ΔV m - ΔV_min) / σ ^ 2)) /
        (∑ m ∈ S, Γ m)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0 / ∑ m ∈ S, Γ m)) :=
    tendsto_const_nhds.add (htail.div_const _)
  rw [zero_div, add_zero] at hlim
  exact hlim.congr' (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ (hratio_eq σ hσ.ne').symm)

/-- **Freidlin--Wentzell logarithmic quasipotential limit (Eq. 119)**:
`-σ² log (fwMultiChannelRate Γ ΔV σ) → ΔV_min` as `σ → 0+` when `0 < ∑_{m ∈ S} Γ m`. -/
theorem tendsto_neg_sq_mul_log_fwMultiChannelRate {K : ℕ} (Γ ΔV : Fin K → ℝ) (S : Finset (Fin K))
    (ΔV_min : ℝ) (hmin : ∀ m ∈ S, ΔV m = ΔV_min)
    (hgap : ∀ m, m ∉ S → ΔV_min < ΔV m) (hΓ : 0 < ∑ m ∈ S, Γ m) :
    Tendsto (fun σ : ℝ ↦ -σ ^ 2 * Real.log (fwMultiChannelRate Γ ΔV σ))
      (𝓝[>] (0 : ℝ)) (𝓝 ΔV_min) := by
  have heq := fwMultiChannelRate_isEquivalent Γ ΔV S ΔV_min hmin hgap hΓ.ne'
  have hratio : Tendsto (fun σ : ℝ ↦
      fwMultiChannelRate Γ ΔV σ / ((∑ m ∈ S, Γ m) * Real.exp (-ΔV_min / σ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (eventually_mem_nhdsWithin.mono fun _ _ ↦ mul_ne_zero hΓ.ne' (Real.exp_pos _).ne')).mp heq
  have hlog_ratio : Tendsto (fun σ : ℝ ↦
      Real.log (fwMultiChannelRate Γ ΔV σ / ((∑ m ∈ S, Γ m) * Real.exp (-ΔV_min / σ ^ 2))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).trans_eq (congrArg 𝓝 Real.log_one)
  have hσ2 : Tendsto (fun σ : ℝ ↦ -σ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (((continuous_pow 2).neg.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq (by norm_num)
  have hprod1 : Tendsto (fun σ : ℝ ↦
      (-σ ^ 2) * Real.log (fwMultiChannelRate Γ ΔV σ /
        ((∑ m ∈ S, Γ m) * Real.exp (-ΔV_min / σ ^ 2)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hσ2.mul hlog_ratio
  have hprod2 : Tendsto (fun σ : ℝ ↦ (-σ ^ 2) * Real.log (∑ m ∈ S, Γ m)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    by simpa using hσ2.mul tendsto_const_nhds
  have hpos_ev : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), 0 < fwMultiChannelRate Γ ΔV σ := by
    filter_upwards [hratio.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
      σ hσ
    have hden : 0 < (∑ m ∈ S, Γ m) * Real.exp (-ΔV_min / σ ^ 2) :=
      mul_pos hΓ (Real.exp_pos _)
    exact (div_pos_iff_of_pos_right hden).mp (by linarith)
  have hsum := hprod1.add (hprod2.add_const ΔV_min)
  rw [zero_add, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpos_ev] with σ (hσ : 0 < σ) hrate
  have hexp_pos : 0 < (∑ m ∈ S, Γ m) * Real.exp (-ΔV_min / σ ^ 2) :=
    mul_pos hΓ (Real.exp_pos _)
  rw [Real.log_div hrate.ne' hexp_pos.ne', Real.log_mul hΓ.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hσ.ne']
  ring

/-- Link between `reducedTransitionMatrix` entry `q_{ab}(σ)` and multi-channel Freidlin--Wentzell
rates when `q_{ab}(σ) ~ fwMultiChannelRate Γ ΔV σ` (Eqs. 119--120). -/
theorem reducedTransitionMatrix_of_ne_fwMultiChannel {ι : Type*} [Fintype ι]
    (κ : ℝ → ι → ℝ) (p : ℝ → ι → ι → ℝ) {a b : ι} (hab : a ≠ b) {K : ℕ} (Γ ΔV : Fin K → ℝ)
    (hq : (fun σ ↦ reducedTransitionMatrix (κ σ) (p σ) a b) ~[𝓝[>] (0 : ℝ)]
      fwMultiChannelRate Γ ΔV)
    (S : Finset (Fin K)) (ΔV_min : ℝ) (hmin : ∀ m ∈ S, ΔV m = ΔV_min)
    (hgap : ∀ m, m ∉ S → ΔV_min < ΔV m) (hΓ : (∑ m ∈ S, Γ m) ≠ 0) :
    (fun σ ↦ κ σ a * p σ a b) ~[𝓝[>] (0 : ℝ)]
      fun σ ↦ (∑ m ∈ S, Γ m) * Real.exp (-ΔV_min / σ ^ 2) :=
  (hq.congr_left (Eventually.of_forall fun _ ↦ reducedTransitionMatrix_of_ne _ _ hab)).trans
    (fwMultiChannelRate_isEquivalent Γ ΔV S ΔV_min hmin hgap hΓ)

end FreidlinWentzellMultiChannel

section FoldHazardsAndGirsanovDoob

/-- **Fixed-parameter metastable jump probability** `1 - exp (-T q)` (Eq. 122), unified with
`FoldExample.escapeHazard`. -/
def jumpHazardConst (T q : ℝ) : ℝ := escapeHazard T q

theorem jumpHazardConst_eq_escapeHazard (T q : ℝ) :
    jumpHazardConst T q = escapeHazard T q := by
  rw [jumpHazardConst]

theorem jumpHazardConst_def (T q : ℝ) :
    jumpHazardConst T q = 1 - Real.exp (-T * q) := by
  rw [jumpHazardConst_eq_escapeHazard, escapeHazard_def]

theorem jumpHazardConst_bounds {T q : ℝ} (hT : 0 ≤ T) (hq : 0 ≤ q) :
    0 ≤ jumpHazardConst T q ∧ jumpHazardConst T q < 1 := by
  simpa only [jumpHazardConst_eq_escapeHazard, Set.mem_Ico] using escapeHazard_mem_Ico hT hq

theorem jumpHazardConst_le_mul (T q : ℝ) : jumpHazardConst T q ≤ T * q := by
  rw [jumpHazardConst_def]
  linarith [Real.add_one_le_exp (-T * q)]

theorem jumpHazardConst_mono_rate {T q₁ q₂ : ℝ} (hT : 0 ≤ T) (hq : q₁ ≤ q₂) :
    jumpHazardConst T q₁ ≤ jumpHazardConst T q₂ := by
  rw [jumpHazardConst_def, jumpHazardConst_def]
  have hle : -T * q₂ ≤ -T * q₁ := by nlinarith
  linarith [Real.exp_le_exp.mpr hle]

/-- **Two-state irreversible jump semigroup recovery (Eq. 122)**:
for the one-way transition generator `Q = reducedTransitionMatrix ![q, 0] (if · = · then 0 else 1)`,
the finite-time survival/jump entry `(exp (T • Q))_{01}` equals both `jumpHazardConst T q` and
`FoldExample.escapeHazard T q`. -/
theorem exp_twoState_irreversible_offDiag (T q : ℝ) :
    let Q := reducedTransitionMatrix ![q, (0 : ℝ)] (fun a b : Fin 2 ↦ if a = b then 0 else 1)
    NormedSpace.exp (T • Q) 0 1 = jumpHazardConst T q ∧
      NormedSpace.exp (T • Q) 0 1 = escapeHazard T q := by
  intro Q
  open scoped Matrix.Norms.Operator in
  have hQ_eq : Q = !![-q, q; (0 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j
    · dsimp only [Q]; rw [reducedTransitionMatrix_diag]; simp [Fin.sum_univ_two]
    · dsimp only [Q]; rw [reducedTransitionMatrix_of_ne _ _ (by decide)]; simp
    · dsimp only [Q]; rw [reducedTransitionMatrix_of_ne _ _ (by decide)]; simp
    · dsimp only [Q]; rw [reducedTransitionMatrix_diag]; simp
  have hQ2 : (T • Q) * (T • Q) = (-T * q) • (T • Q) := by
    rw [hQ_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hpow : ∀ k : ℕ, (T • Q) ^ (k + 1) = (-T * q) ^ k • (T • Q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, hQ2, smul_smul, pow_succ]
  have hentry : ∀ n : ℕ, (((n.factorial : ℝ)⁻¹ • (T • Q) ^ n) 0 1) =
      (if n = 0 then (1 : ℝ) else 0) - (n.factorial : ℝ)⁻¹ * (-T * q) ^ n := by
    intro n
    cases n with
    | zero => simp
    | succ k =>
      have h01 : Q 0 1 = q := by rw [hQ_eq]; simp
      rw [Matrix.smul_apply, smul_eq_mul, hpow k, Matrix.smul_apply, smul_eq_mul,
        Matrix.smul_apply, smul_eq_mul, h01,
        show (if k + 1 = 0 then (1 : ℝ) else 0) = 0 by simp,
        zero_sub, pow_succ]
      ring
  let eval01 : Matrix (Fin 2) (Fin 2) ℝ →+ ℝ :=
    { toFun := fun A ↦ A 0 1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have heval_cont : Continuous eval01 := continuous_apply_apply 0 1
  have hsum1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (T • Q) ^ n) 0 1)
      (NormedSpace.exp (T • Q) 0 1) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (T • Q)).map eval01 heval_cont
  have hsum2 : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 0) -
      (n.factorial : ℝ)⁻¹ * (-T * q) ^ n) (1 - Real.exp (-T * q)) := by
    have h0sum : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else (0 : ℝ)) 1 :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨{0}, fun s hs ↦ by
        simp [Finset.sum_ite_eq', Finset.singleton_subset_iff.mp hs]⟩)
    have hrexp : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (-T * q) ^ n) (Real.exp (-T * q)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-T * q)).congr_fun fun n ↦ rfl
    exact h0sum.sub hrexp
  have h01 : NormedSpace.exp (T • Q) 0 1 = 1 - Real.exp (-T * q) :=
    (hsum1.congr_fun fun n ↦ (hentry n).symm).unique hsum2
  exact ⟨h01.trans (jumpHazardConst_def T q).symm, h01.trans (escapeHazard_def T q).symm⟩

/-- **Slowly ramped metastable jump hazard** `1 - exp (-∫₀^T q(s) ds)` (Eq. 123). -/
def jumpHazardRamped (T : ℝ) (q : ℝ → ℝ) : ℝ :=
  1 - Real.exp (-∫ t in (0 : ℝ)..T, q t)

theorem jumpHazardRamped_def (T : ℝ) (q : ℝ → ℝ) :
    jumpHazardRamped T q = 1 - Real.exp (-∫ t in (0 : ℝ)..T, q t) := by
  rw [jumpHazardRamped]

theorem jumpHazardRamped_const (T q : ℝ) :
    jumpHazardRamped T (fun _ ↦ q) = jumpHazardConst T q := by
  rw [jumpHazardRamped_def, jumpHazardConst_def, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, neg_mul]

theorem jumpHazardRamped_bounds {T : ℝ} (hT : 0 ≤ T) {q : ℝ → ℝ}
    (hq_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ q t) :
    0 ≤ jumpHazardRamped T q ∧ jumpHazardRamped T q < 1 := by
  rw [jumpHazardRamped_def]
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, q t :=
    intervalIntegral.integral_nonneg hT hq_nn
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn)),
    sub_lt_self _ (Real.exp_pos _)⟩

theorem jumpHazardRamped_mono {T : ℝ} (hT : 0 ≤ T) {q₁ q₂ : ℝ → ℝ}
    (h1 : IntervalIntegrable q₁ volume 0 T) (h2 : IntervalIntegrable q₂ volume 0 T)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, q₁ t ≤ q₂ t) :
    jumpHazardRamped T q₁ ≤ jumpHazardRamped T q₂ := by
  rw [jumpHazardRamped_def, jumpHazardRamped_def]
  have hint := intervalIntegral.integral_mono_on hT h1 h2 hle
  linarith [Real.exp_le_exp.mpr (neg_le_neg hint)]

section GirsanovDoobDuality

variable {d q : ℕ}

/-- **Logarithmic-gradient Girsanov control** `u_Q(x) = σ D(x)ᵀ ∇ log h(x)` (Eqs. 128, 131). -/
def qControl (σ : ℝ) (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin q → ℝ :=
  σ • Matrix.mulVec (D x).transpose (fun j ↦ eucPartial j (Real.log ∘ h) x)

theorem qControl_def (σ : ℝ) (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qControl σ D h x =
      σ • Matrix.mulVec (D x).transpose (fun j ↦ eucPartial j (Real.log ∘ h) x) := by
  rw [qControl]

/-- **Time-dependent finite-time Koopman optimal Girsanov control**
`u*(x, t) = σ D(x)ᵀ ∇ log (P_{T-t} h)(x)` (Eq. 126). -/
def koopmanControlTime (σ : ℝ) (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (P : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin q → ℝ :=
  qControl σ D (P (T - t) h) x

theorem koopmanControlTime_def (σ : ℝ) (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (P : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    koopmanControlTime σ D P h T t x = qControl σ D (P (T - t) h) x := by
  rw [koopmanControlTime]

/-- **Time-dependent finite-horizon survival control**
`u_T*(x, t) = σ D(x)ᵀ ∇ log (P_{T-t}^D 1)(x)` (Eq. 133). -/
def survivalControlTime (σ : ℝ) (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (P_D : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin q → ℝ :=
  koopmanControlTime σ D P_D (fun _ ↦ 1) T t x

theorem survivalControlTime_def (σ : ℝ) (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (P_D : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    survivalControlTime σ D P_D T t x = qControl σ D (P_D (T - t) (fun _ ↦ 1)) x := by
  rw [survivalControlTime, koopmanControlTime_def]

/-- **Controlled SDE drift** `b(x) + σ D(x) u(x)` (Eq. 125). -/
def controlledDrift (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin q → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  b x + (EuclideanSpace.equiv (Fin d) ℝ).symm (Matrix.mulVec (σ • D x) (u x))

theorem controlledDrift_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin q → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    controlledDrift b σ D u x =
      b x + (EuclideanSpace.equiv (Fin d) ℝ).symm (Matrix.mulVec (σ • D x) (u x)) := by
  rw [controlledDrift]

/-- Positive scalar scaling disappears under `∇ log`: `u_Q(x; c h) = u_Q(x; h)` (Eqs. 127--128).
-/
theorem qControl_const_mul (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ) {c : ℝ} (hc : 0 < c)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : 0 < h x) (hh : DifferentiableAt ℝ h x) :
    qControl σ D (fun y ↦ c * h y) x = qControl σ D h x := by
  rw [qControl_def, qControl_def]
  have heq : (fun j : Fin d ↦ eucPartial j (Real.log ∘ fun y ↦ c * h y) x) =
      fun j : Fin d ↦ eucPartial j (Real.log ∘ h) x := by
    ext j
    change eucPartial j (fun y ↦ Real.log (c * h y)) x = eucPartial j (fun y ↦ Real.log (h y)) x
    rw [eucPartial_comp_scalar j (Real.differentiableAt_log (mul_pos hc hx).ne') (hh.const_mul c),
      eucPartial_comp_scalar j (Real.differentiableAt_log hx.ne') hh, Real.deriv_log,
      Real.deriv_log]
    have hmul : eucPartial j (fun y ↦ c * h y) x = c * eucPartial j h x := by
      rw [eucPartial_apply, eucPartial_apply, fderiv_const_mul hh c, _root_.smul_apply,
        smul_eq_mul]
    rw [hmul]
    have hc0 : c ≠ 0 := hc.ne'
    have hh0 : h x ≠ 0 := hx.ne'
    field_simp [hc0, hh0]
  rw [heq]

/-- **Eigenfunction Koopman control reduces to time-independent Doob `u_Q` (Eqs. 127--128)**:
if `P_{T-t} h = c h` with `c > 0`, then `u*(x, t) = u_Q(x)` identically in `t`. -/
theorem koopmanControlTime_eq_qControl_of_eig (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (P : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {T t c : ℝ} (hc : 0 < c)
    (heig : P (T - t) h = fun y ↦ c * h y) {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < h x)
    (hh : DifferentiableAt ℝ h x) :
    koopmanControlTime σ D P h T t x = qControl σ D h x := by
  rw [koopmanControlTime_def, heig]
  exact qControl_const_mul σ D hc hx hh

/-- **Long-horizon limit `u_T*(x, t) → u_Q(x)` (Eqs. 133--135)**:
when `e^{-λ₀ r} P_r^D 1(x) → c h(x)` together with its gradient as `r → ∞` (`c > 0`, `h(x) > 0`),
the time-dependent finite-horizon survival control converges pointwise to `u_Q(x)`. -/
theorem tendsto_survivalControlTime_qControl (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (P_D : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {lam0 c t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hc : 0 < c) (hx : 0 < h x) (hh : DifferentiableAt ℝ h x)
    (hpos : ∀ᶠ r : ℝ in atTop, 0 < P_D r (fun _ ↦ 1) x)
    (hdiff : ∀ᶠ r : ℝ in atTop, DifferentiableAt ℝ (P_D r (fun _ ↦ 1)) x)
    (hlim : Tendsto (fun r : ℝ ↦ Real.exp (-lam0 * r) * P_D r (fun _ ↦ 1) x)
      atTop (𝓝 (c * h x)))
    (hgrad : ∀ j : Fin d,
      Tendsto (fun r : ℝ ↦ Real.exp (-lam0 * r) * eucPartial j (P_D r (fun _ ↦ 1)) x)
        atTop (𝓝 (c * eucPartial j h x))) :
    Tendsto (fun T : ℝ ↦ survivalControlTime σ D P_D T t x) atTop (𝓝 (qControl σ D h x)) := by
  have hshift : Tendsto (fun T : ℝ ↦ T - t) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    exact eventually_atTop.mpr ⟨b + t, fun T hT ↦ by linarith⟩
  have hcomp_grad : ∀ j : Fin d,
      Tendsto (fun r : ℝ ↦ eucPartial j (Real.log ∘ P_D r (fun _ ↦ 1)) x)
        atTop (𝓝 (eucPartial j (Real.log ∘ h) x)) := fun j ↦ by
    have hdiv := (hgrad j).div hlim (mul_pos hc hx).ne'
    have hlim_eq : c * eucPartial j h x / (c * h x) = eucPartial j (Real.log ∘ h) x := by
      change c * eucPartial j h x / (c * h x) = eucPartial j (fun y ↦ Real.log (h y)) x
      rw [eucPartial_comp_scalar j (Real.differentiableAt_log hx.ne') hh, Real.deriv_log]
      field_simp [hc.ne', hx.ne']
    rw [hlim_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hpos, hdiff] with r hr_pos hr_diff
    change Real.exp (-lam0 * r) * eucPartial j (P_D r (fun _ ↦ 1)) x /
        (Real.exp (-lam0 * r) * P_D r (fun _ ↦ 1) x) =
      eucPartial j (fun y ↦ Real.log (P_D r (fun _ ↦ 1) y)) x
    rw [eucPartial_comp_scalar j (Real.differentiableAt_log hr_pos.ne') hr_diff, Real.deriv_log]
    field_simp [(Real.exp_pos (-lam0 * r)).ne', hr_pos.ne']
  have hvec : Tendsto (fun r : ℝ ↦
      σ • Matrix.mulVec (D x).transpose (fun j ↦ eucPartial j (Real.log ∘ P_D r (fun _ ↦ 1)) x))
      atTop (𝓝 (σ • Matrix.mulVec (D x).transpose (fun j ↦ eucPartial j (Real.log ∘ h) x))) := by
    refine tendsto_const_nhds.smul (tendsto_pi_nhds.mpr fun k ↦ ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_const_nhds.mul (hcomp_grad j)
  refine (hvec.comp hshift).congr (fun T ↦ ?_)
  simp only [Function.comp_apply, survivalControlTime_def, qControl_def]

/-- **Controlled drift under `u_Q` (Eq. 129)**:
`b(x) + σ D(x) u_Q(x) = b(x) + σ² (D(x) D(x)ᵀ) ∇ log h(x)`. -/
theorem controlledDrift_qControl_eq
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    controlledDrift b σ D (qControl σ D h) x =
      b x + (σ ^ 2) • (EuclideanSpace.equiv (Fin d) ℝ).symm
        (Matrix.mulVec (D x * (D x).transpose) (fun j ↦ eucPartial j (Real.log ∘ h) x)) := by
  rw [controlledDrift_def, qControl_def]
  congr 1
  have hmv : Matrix.mulVec (σ • D x)
      (σ • Matrix.mulVec (D x).transpose (fun j ↦ eucPartial j (Real.log ∘ h) x)) =
      (σ ^ 2) • Matrix.mulVec (D x * (D x).transpose)
        (fun j ↦ eucPartial j (Real.log ∘ h) x) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul, pow_two]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmv, ContinuousLinearEquiv.map_smul]

/-- **Girsanov--Doob generator equivalence (Eq. 130)**:
running the original diffusion under `u_Q` produces the Doob `Q`-process generator
`K^Q f = h⁻¹ (K(h f) - (K h) f)`. -/
theorem eucDiffusionGenerator_controlledDrift_qControl
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    {h f : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < h x) :
    let A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun y ↦ (σ ^ 2) • (D y * (D y).transpose)
    eucDiffusionGenerator (controlledDrift b σ D (qControl σ D h)) A f x =
      (h x)⁻¹ * (eucDiffusionGenerator b A (fun y ↦ h y * f y) x -
        eucDiffusionGenerator b A h x * f x) := by
  intro A
  rw [eucDiffusionGenerator_def, controlledDrift_qControl_eq, inner_add_left,
    real_inner_smul_left, add_right_comm, ← eucDiffusionGenerator_def]
  exact (eucDiffusionGenerator_doobTransform_diffCoeff b D σ hh hf hx).symm

/-- **Multidimensional Girsanov drift theorem & unbiased rare-event killed estimator
(Eqs. 125, 136)**: on canonical `q`-dimensional Wiener space `(MultiWienerSpace (Fin q),
multiWienerFiltration (Fin q), multiWienerMeasure (Fin q))`, given a continuous adapted state
process `X : ℝ≥0 → MultiWienerSpace (Fin q) → EuclideanSpace ℝ (Fin d)`, a bounded continuous
control `u(t, x) ∈ ℝ^q`, and the first exit time `τ = hittingAfter X Wᶜ 0` from an open domain
`W ⊆ ℝ^d`:
1. `τ` is a filtration stopping time;
2. with `H_k(t, ω) = u_k(min t T, X_{min t T}(ω))` and `Z = multiStochasticExp H`, the Girsanov
   measure `ℚ = multiGirsanovMeasure H T` is an equivalent probability measure (`ℚ ≪ ℙ`, `ℙ ≪ ℚ`)
   under which each shifted coordinate `multiGirsanovDrift H T k` is a continuous Brownian motion;
3. for any measurable `φ` integrable on survivors `{T < τ}` under `ℙ`, reweighting killed
   survivors by `Z_T⁻¹` is `ℚ`-integrable on `{T < τ}` and unbiased (`𝔼_ℚ[Z_T⁻¹ φ(X_T) 1_{T<τ}]
   = 𝔼_ℙ[φ(X_T) 1_{T<τ}]`). -/
theorem girsanov_unbiased_killed_estimator {d q : ℕ}
    (X : ℝ≥0 → MultiWienerSpace (Fin q) → EuclideanSpace ℝ (Fin d))
    (hX_adap : Adapted (multiWienerFiltration (Fin q)) X)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → Fin q → ℝ)
    (hu_cont : Continuous (Function.uncurry u))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k : Fin q, ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, |u s x k| ≤ K)
    (W : Set (EuclideanSpace ℝ (Fin d))) (hW_open : IsOpen W)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun ω ↦ φ (X T ω))
      {ω | (T : WithTop ℝ≥0) < hittingAfter X Wᶜ 0 ω} (multiWienerMeasure (Fin q))) :
    let P := multiWienerMeasure (Fin q)
    let H : Fin q → ℝ≥0 → MultiWienerSpace (Fin q) → ℝ :=
      fun k t ω ↦ u (min (t : ℝ) (T : ℝ)) (X (min t T) ω) k
    let τ := hittingAfter X Wᶜ 0
    let Z := multiStochasticExp H
    let Q := multiGirsanovMeasure H T
    IsStoppingTime (multiWienerFiltration (Fin q)) τ ∧
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      (∀ k : Fin q,
        IsFilteredPreBrownianReal (multiWienerFiltration (Fin q)) (multiGirsanovDrift H T k) Q ∧
        IsBrownianReal (multiGirsanovDrift H T k) Q) ∧
      IntegrableOn (fun ω ↦ (Z T ω)⁻¹ * φ (X T ω)) {ω | (T : WithTop ℝ≥0) < τ ω} Q ∧
      ∫ ω in {ω | (T : WithTop ℝ≥0) < τ ω}, (Z T ω)⁻¹ * φ (X T ω) ∂Q =
        ∫ ω in {ω | (T : WithTop ℝ≥0) < τ ω}, φ (X T ω) ∂P := by
  intro P H τ Z Q
  let ℱ := multiWienerFiltration (Fin q)
  have hH_adap (k : Fin q) : StronglyAdapted ℱ (H k) := fun t ↦ by
    have hXt : Measurable[ℱ t] (fun ω ↦ X (min t T) ω) :=
      (hX_adap (min t T)).mono (ℱ.mono (min_le_left t T)) le_rfl
    have huk : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2 k) :=
      ((continuous_apply k).comp hu_cont).measurable
    exact (huk.comp (measurable_const.prodMk hXt)).stronglyMeasurable
  have hH_cont (k : Fin q) (ω : MultiWienerSpace (Fin q)) : Continuous (fun t ↦ H k t ω) :=
    ((continuous_apply k).comp hu_cont).comp
      ((NNReal.continuous_coe.min continuous_const).prodMk
        ((hX_cont ω).comp (continuous_id.min continuous_const)))
  have hH_pred (k : Fin q) : IsStronglyPredictable ℱ (H k) :=
    (hH_adap k).isStronglyPredictable_of_continuous (hH_cont k)
  have hH_bdd (k : Fin q) (t : ℝ≥0) (ω : MultiWienerSpace (Fin q)) : |H k t ω| ≤ max K 0 :=
    (hbdd k _ ⟨le_min t.coe_nonneg T.coe_nonneg, min_le_right _ _⟩ _).trans (le_max_left K 0)
  have hH_loc (k : Fin q) : LocallyBrownianIntegrable ℱ P (H k) :=
    (brownianIntegrable_of_bound (hH_pred k) (hH_bdd k)).locallyBrownianIntegrable
  have hbdd_Ioc : ∀ k : Fin q, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ max K 0 :=
    fun k s _ ω ↦ hH_bdd k s ω
  have hτ_stop : IsStoppingTime ℱ τ :=
    hX_adap.isStoppingTime_hittingAfter_compl_of_isOpen hX_cont hW_open 0
  have hA_meas : MeasurableSet {ω | (T : WithTop ℝ≥0) < τ ω} := by
    have hcompl : {ω | (T : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (T : WithTop ℝ≥0)}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hcompl]
    exact ℱ.le T _ (hτ_stop.measurableSet_le T).compl
  have hZ_meas : Measurable (Z T) :=
    ((stronglyAdapted_multiStochasticExp hH_pred T).mono (ℱ.le T)).measurable
  have hXT_meas : Measurable (fun ω ↦ X T ω) := (hX_adap T).mono (ℱ.le T) le_rfl
  have hf_meas : Measurable (fun ω ↦ (Z T ω)⁻¹ * φ (X T ω)) :=
    hZ_meas.inv.mul (hφ_meas.comp hXT_meas)
  have hf_int : IntegrableOn (fun ω ↦ (Z T ω)⁻¹ * φ (X T ω)) {ω | (T : WithTop ℝ≥0) < τ ω} Q := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < τ ω}, ‖(Z T ω)⁻¹ * φ (X T ω)‖ₑ ∂Q =
        ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < τ ω}, ‖φ (X T ω)‖ₑ ∂P := by
      dsimp only [Q]
      rw [multiGirsanovMeasure_def, girsanovMeasure_def]
      change ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < τ ω}, ‖(Z T ω)⁻¹ * φ (X T ω)‖ₑ
          ∂(P.withDensity (ENNReal.ofReal ∘ Z T)) = _
      rw [setLIntegral_withDensity_eq_setLIntegral_mul P
        (ENNReal.measurable_ofReal.comp hZ_meas) hf_meas.eNorm hA_meas]
      refine lintegral_congr fun ω ↦ ?_
      have hZ_pos : 0 < Z T ω := multiStochasticExp_pos H T ω
      simp only [Pi.mul_apply, Function.comp_apply, eNorm_mul,
        Real.eNorm_eq_ofReal (inv_pos.mpr hZ_pos).le]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hZ_pos.le, mul_inv_cancel₀ hZ_pos.ne',
        ENNReal.ofReal_one, one_mul]
    rw [heq]
    exact hφ_int.hasFiniteIntegral
  refine ⟨hτ_stop, isProbabilityMeasure_multiGirsanovMeasure hH_loc hbdd_Ioc,
    multiGirsanovMeasure_absolutelyContinuous H T,
    absolutelyContinuous_multiGirsanovMeasure hH_pred T,
    fun k ↦ isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc hH_loc hbdd_Ioc k,
    hf_int, ?_⟩
  rw [setIntegral_multiGirsanovMeasure_eq hH_pred T hA_meas]
  refine setIntegral_congr_fun hA_meas fun ω _ ↦ ?_
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (multiStochasticExp_pos H T ω).ne', one_mul]

/-- **Multidimensional zero-variance optimality of `koopmanControlTime` (Eq. 126)**:
on `MultiWienerSpace (Fin q)`, if the stopped `[0, T]` backward Koopman martingale
`M_{t ∧ T} = (P_{T - (t ∧ T)} h)(X_{t ∧ T})` satisfies `dM_{t ∧ T} = 1_{t ≤ T} ∑_{k=1}^q σ
(D(X_t)ᵀ ∇P_{T-t} h(X_t))_k dW_t^{(k)}` with zero diffusion after `T` (`P_0 h = h`,
`X_0 = x₀` `ℙ`-a.s., and bounded `koopmanControlTime`), then applying the multi-Brownian Itô
formula to `log M_{t ∧ T}` yields `h(X_T) = (P_T h)(x₀) · Z_T` `ℙ`-a.s., so `Z_T⁻¹ h(X_T)` is
`ℚ`-a.s. constant equal to `(P_T h)(x₀)` with exact expectation and zero variance under `ℚ`. -/
theorem girsanov_zero_variance_of_koopman_control {d q : ℕ}
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ) (σ : ℝ)
    (P_op : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin q) → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) {K : ℝ}
    (hP0 : P_op 0 h = h)
    (hX0 : ∀ᵐ ω ∂(multiWienerMeasure (Fin q)), X 0 ω = x₀)
    (hP_pos : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, 0 < P_op s h x)
    (hP_diff : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), Differentiable ℝ (P_op s h))
    (hbdd : ∀ k : Fin q, ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x,
      |koopmanControlTime σ D P_op h T s x k| ≤ K)
    (hM_ito : IsMultiLocalItoProcess
      (fun t ω ↦ P_op ((T : ℝ) - (min t T : ℝ)) h (X (min t T) ω))
      (fun ω ↦ P_op (T : ℝ) h (X 0 ω)) 0
      (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ T then
        σ * Matrix.mulVec (D (X t ω)).transpose
          (fun j ↦ eucPartial j (P_op ((T : ℝ) - (t : ℝ)) h) (X t ω)) k else 0)) :
    let P := multiWienerMeasure (Fin q)
    let H : Fin q → ℝ≥0 → MultiWienerSpace (Fin q) → ℝ :=
      fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ T then
        koopmanControlTime σ D P_op h T (t : ℝ) (X t ω) k else 0
    let Z := multiStochasticExp H
    let Q := multiGirsanovMeasure H T
    ((fun ω ↦ h (X T ω)) =ᵐ[P] fun ω ↦ P_op (T : ℝ) h x₀ * Z T ω) ∧
      IsProbabilityMeasure Q ∧
      (∀ k : Fin q,
        IsFilteredPreBrownianReal (multiWienerFiltration (Fin q)) (multiGirsanovDrift H T k) Q ∧
        IsBrownianReal (multiGirsanovDrift H T k) Q) ∧
      (∫ ω, h (X T ω) ∂P = P_op (T : ℝ) h x₀) ∧
      (∀ᵐ ω ∂Q, (Z T ω)⁻¹ * h (X T ω) = P_op (T : ℝ) h x₀) ∧
      (∫ ω, (Z T ω)⁻¹ * h (X T ω) ∂Q = P_op (T : ℝ) h x₀) ∧
      (∫ ω, ((Z T ω)⁻¹ * h (X T ω) - P_op (T : ℝ) h x₀) ^ 2 ∂Q = 0) := by
  intro P H Z Q
  let ℱ := multiWienerFiltration (Fin q)
  let Y : ℝ≥0 → MultiWienerSpace (Fin q) → ℝ :=
    fun t ω ↦ P_op ((T : ℝ) - (min t T : ℝ)) h (X (min t T) ω)
  let bY : Fin q → ℝ≥0 → MultiWienerSpace (Fin q) → ℝ :=
    fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ T then
      σ * Matrix.mulVec (D (X t ω)).transpose
        (fun j ↦ eucPartial j (P_op ((T : ℝ) - (t : ℝ)) h) (X t ω)) k else 0
  let τ : MultiWienerSpace (Fin q) → WithTop ℝ≥0 := fun _ ↦ (T : WithTop ℝ≥0)
  have hY_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → Y t ω ∈ Set.Ioi (0 : ℝ) :=
    .of_forall fun ω t ht ↦ by
      have ht' : t ≤ T := WithTop.coe_le_coe.mp ht
      have htr : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht'
      dsimp only [Y]; rw [min_eq_left ht', min_eq_left htr]
      exact hP_pos ((T : ℝ) - (t : ℝ)) ⟨sub_nonneg.mpr htr, sub_le_self _ t.coe_nonneg⟩ (X t ω)
  have hLog := hM_ito.stoppedProcess_comp_contDiffOn (isStoppingTime_const ℱ T) isOpen_Ioi
    (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx) Real.measurable_log hY_pos
  have hH_eq_bLog :
      (fun k (t : ℝ≥0) ω ↦
        if (t : WithTop ℝ≥0) ≤ τ ω then deriv Real.log (Y t ω) * bY k t ω else 0) = H := by
    ext k t ω
    by_cases ht : (t : WithTop ℝ≥0) ≤ T
    · have ht' : t ≤ T := WithTop.coe_le_coe.mp ht
      have htr : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht'
      have hts : (T : ℝ) - (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
        ⟨sub_nonneg.mpr htr, sub_le_self _ t.coe_nonneg⟩
      have hYpos : 0 < P_op ((T : ℝ) - (t : ℝ)) h (X t ω) := hP_pos _ hts (X t ω)
      have hPdiff : DifferentiableAt ℝ (P_op ((T : ℝ) - (t : ℝ)) h) (X t ω) :=
        hP_diff _ hts (X t ω)
      simp only [τ, ht, ↓reduceIte, H, Y, bY, min_eq_left ht', min_eq_left htr,
        koopmanControlTime_def, qControl_def, Pi.smul_apply, smul_eq_mul, Real.deriv_log]
      have hv : (fun j : Fin d ↦ eucPartial j (Real.log ∘ P_op ((T : ℝ) - (t : ℝ)) h) (X t ω)) =
          (P_op ((T : ℝ) - (t : ℝ)) h (X t ω))⁻¹ •
            fun j : Fin d ↦ eucPartial j (P_op ((T : ℝ) - (t : ℝ)) h) (X t ω) := by
        ext j
        change eucPartial j (fun y ↦ Real.log (P_op ((T : ℝ) - (t : ℝ)) h y)) (X t ω) = _
        rw [eucPartial_comp_scalar j (Real.differentiableAt_log hYpos.ne') hPdiff, Real.deriv_log,
          Pi.smul_apply, smul_eq_mul]
      rw [hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [τ, ht, ↓reduceIte, H]
  have ha_eq :
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          deriv Real.log (Y t ω) * 0 +
            (1 / 2 : ℝ) * deriv (deriv Real.log) (Y t ω) * ∑ k : Fin q, (bY k t ω) ^ 2
        else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ T then
        -(1 / 2 : ℝ) * ∑ k : Fin q, (H k t ω) ^ 2 else 0 := by
    ext t ω
    by_cases ht : (t : WithTop ℝ≥0) ≤ T
    · have hH_val (k : Fin q) : H k t ω = (Y t ω)⁻¹ * bY k t ω := by
        rw [← hH_eq_bLog]; dsimp only [τ]; simp only [ht, ↓reduceIte, Real.deriv_log]
      have hd2 : deriv (deriv Real.log) (Y t ω) = -((Y t ω) ^ 2)⁻¹ := by
        rw [Real.deriv_log', deriv_inv]
      simp only [τ, ht, ↓reduceIte, mul_zero, zero_add, hd2, hH_val, mul_pow, ← Finset.mul_sum]
      ring
    · simp only [τ, ht, ↓reduceIte]
  simp only [Pi.zero_apply] at hLog
  rw [hH_eq_bLog, ha_eq] at hLog
  have hH_loc (k : Fin q) : LocallyBrownianIntegrable ℱ P (H k) :=
    hLog.locallyBrownianIntegrable_diff k
  have hbdd_Ioc : ∀ k : Fin q, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ max K 0 := by
    intro k s hs ω
    have hs_le : (s : WithTop ℝ≥0) ≤ T := WithTop.coe_le_coe.mpr hs.2
    dsimp only [H]
    simp only [hs_le, ↓reduceIte]
    exact (hbdd k (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩ (X s ω)).trans
      (le_max_left K 0)
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH_loc hbdd_Ioc
  have hae_sq : ∀ᵐ ω ∂P, ∀ k : Fin q,
      IntegrableOn (fun s ↦ (H k s ω) ^ 2) (Set.Ioc 0 T) nnvolume :=
    ae_all_iff.mpr fun k ↦ (hH_loc k).ae_integrableOn_sq.mono fun _ h ↦ h T
  have hae_P : (fun ω ↦ h (X T ω)) =ᵐ[P] fun ω ↦ P_op (T : ℝ) h x₀ * Z T ω := by
    filter_upwards [hLog.eq_indist.ae_eq_eval T, hX0, hae_sq] with ω hω hω0 hsq
    have hLHS : stoppedProcess (fun t ω' ↦ Real.log (Y t ω')) τ T ω = Real.log (h (X T ω)) := by
      rw [stoppedProcess_eq_of_le (show (T : WithTop ℝ≥0) ≤ τ ω from le_rfl)]
      simp only [Y, min_self, sub_self, hP0]
    have hInt : (∫ s in Set.Ioc 0 T,
        (if (s : WithTop ℝ≥0) ≤ T then -(1 / 2 : ℝ) * ∑ k : Fin q, (H k s ω) ^ 2 else 0)
        ∂nnvolume) = ∑ k : Fin q, -(1 / 2 : ℝ) * itoQuadVar (H k) T ω := by
      have hfun : Set.EqOn
          (fun s : ℝ≥0 ↦
            if (s : WithTop ℝ≥0) ≤ T then -(1 / 2 : ℝ) * ∑ k : Fin q, (H k s ω) ^ 2 else 0)
          (fun s : ℝ≥0 ↦ ∑ k : Fin q, -(1 / 2 : ℝ) * (H k s ω) ^ 2) (Set.Ioc 0 T) := by
        intro s hs
        simp only [WithTop.coe_le_coe.mpr hs.2, ↓reduceIte, Finset.mul_sum]
      rw [setIntegral_congr_fun measurableSet_Ioc hfun,
        integral_finsetSum Finset.univ fun k _ ↦ (hsq k).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, itoQuadVar_apply]
    have hlog_eq : Real.log (h (X T ω)) = Real.log (P_op (T : ℝ) h x₀) + ∑ k : Fin q,
        ((isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral (H k) T ω -
          (1 / 2 : ℝ) * itoQuadVar (H k) T ω) := by
      dsimp only [Y, τ] at hLHS
      rw [hLHS, hInt, hω0, multiWienerLocalItoIntegral_apply, add_assoc] at hω
      refine hω.trans ?_
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hh_pos : 0 < h (X T ω) := by
      simpa [hP0] using hP_pos 0 ⟨le_rfl, T.coe_nonneg⟩ (X T ω)
    have hPT_pos : 0 < P_op (T : ℝ) h x₀ := hP_pos (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩ x₀
    have hexp := congrArg Real.exp hlog_eq
    rw [Real.exp_log hh_pos, Real.exp_add, Real.exp_log hPT_pos, Real.exp_sum] at hexp
    refine hexp.trans ?_
    congr 1
    rw [show Z = multiStochasticExp H from rfl, multiStochasticExp_apply]
    exact Finset.prod_congr rfl fun k _ ↦
      ((isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_apply (H k) T ω).symm
  have hae_Q : ∀ᵐ ω ∂Q, (Z T ω)⁻¹ * h (X T ω) = P_op (T : ℝ) h x₀ := by
    filter_upwards [(multiGirsanovMeasure_absolutelyContinuous H T).ae_eq hae_P] with ω hω
    rw [hω, mul_left_comm, inv_mul_cancel₀ (multiStochasticExp_pos H T ω).ne', mul_one]
  refine ⟨hae_P, hQ_prob,
    fun k ↦ isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc hH_loc hbdd_Ioc k,
    ?_, hae_Q, ?_, ?_⟩
  · rw [integral_congr_ae hae_P, integral_const_mul,
      (martingale_multiStochasticExp_of_bdd_on_Ioc hH_loc T hbdd_Ioc).2, mul_one]
  · rw [integral_congr_ae hae_Q, integral_const]; simp
  · have hzero : (fun ω ↦ ((Z T ω)⁻¹ * h (X T ω) - P_op (T : ℝ) h x₀) ^ 2) =ᵐ[Q]
        fun _ ↦ (0 : ℝ) := hae_Q.mono fun ω hω ↦ by dsimp only; rw [hω, sub_self, sq, mul_zero]
    rw [integral_congr_ae hzero, integral_zero]

/-- **Surrogate control error bound (Eq. 138)** for `u_hat = σ Dᵀ ∇ log h_hat` vs `u_Q`. -/
theorem norm_qControl_sub_le (σ : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin q) ℝ)
    (h hhat : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ k : Fin q, |qControl σ D h x k - qControl σ D hhat x k| ≤
      |σ| * ∑ j : Fin d, |D x j k| *
        |eucPartial j (Real.log ∘ h) x - eucPartial j (Real.log ∘ hhat) x| := by
  intro k
  rw [qControl_def, qControl_def,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg σ)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← mul_sub, abs_mul]

end GirsanovDoobDuality

end FoldHazardsAndGirsanovDoob

section TwoStateTransitionWitness

/-- **Two-state reduced transition generator witness**: constructs `Q = reducedTransitionMatrix κ p`
on `Fin 2`, verifies `Q.IsMarkovGenerator`, explicit spectrum `{0, -(q₀₁ + q₁₀)} ⊂ {Re ≤ 0}`,
and exact stochastic semigroup exponential `exp(t • Q)`. -/
theorem exists_twoState_reducedTransition (q01 q10 : ℝ) (hq01 : 0 ≤ q01) (hq10 : 0 ≤ q10) :
    let κ : Fin 2 → ℝ := ![q01, q10]
    let p : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = b then 0 else 1
    let Q := reducedTransitionMatrix κ p
    Q.IsMarkovGenerator ∧
    Q.mulVec (fun _ ↦ (1 : ℝ)) = 0 ∧
    Q.mulVec ![-q01, q10] = (-(q01 + q10)) • ![-q01, q10] ∧
    -(q01 + q10) ≤ 0 ∧
    (∀ t : ℝ, 0 ≤ t → ProbabilityTheory.IsStochasticMatrix (NormedSpace.exp (t • Q))) := by
  intro κ p Q
  have hκ : ∀ a, 0 ≤ κ a := fun a ↦ by fin_cases a <;> simp [κ, hq01, hq10]
  have hp : ∀ a b, a ≠ b → 0 ≤ p a b := fun a b hab ↦ by simp [p, hab]
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_reducedTransitionMatrix hκ hp
  refine ⟨hQ, hQ.mulVec_const 1, ?_, by linarith, fun t ht ↦
    isStochasticMatrix_exp_reducedTransitionMatrix hκ hp ht⟩
  ext i
  fin_cases i <;>
    simp [Q, reducedTransitionMatrix_mulVec_apply, κ, p, Fin.sum_univ_two] <;> ring

end TwoStateTransitionWitness

end Papers.arxiv_2609_02614

end
