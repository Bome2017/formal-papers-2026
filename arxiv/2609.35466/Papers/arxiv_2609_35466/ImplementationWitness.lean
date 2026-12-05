module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.MainConvergence

/-!
# Appendix K Environment and Joint Non-Vacuity Witness

Concrete two-state, two-action instantiation of the MDP and linear Fourier critic from Appendix K
(`sec:implementation_details`) of *An analysis of Mirror-Descent Soft Actor-Critic*
(`arXiv:2609.35466v1`):

* `appKMDP`: 2-state ($S = \mathrm{Fin}\ 2$), 2-action ($A = (-1, 1)^2$) entropy-regularized MDP
  with quadratic state-action cost `appKCost`, affine-in-action transition kernel `appKTrans`,
  discount $\gamma = 9/10$, temperature $\tau = 1$, uniform initial distribution
  $\rho = \text{Unif}(S)$, canonical basis feature map $x(s) = e_s \otimes I_2$,
  $\sigma = (3/20, 3/20)$, projection radius $\mathrm{R} = \sqrt{|S|M} = 2$, and step size
  $h = 1/100$.
* Verification of all standing assumptions (`IsBoundedFeatureMap`, `HasPosFeatureEigenvalue` with
  $\lambda_P \ge 1/2$, `HasOccupancyConcentrability` with $A_2 = 2$, `IsC2OnAction`,
  `HasBoundedCriticCurvature`, $0 < R_{\widehat{Q}} < 2\tau$, step-size admissibility
  $h < \frac{\tau}{2\tau + R_{\widehat{Q}}}$, and uniform `IsCriticOracle`).
* Joint instantiation of Theorem 2, Lemma 2, Theorem 1, and Theorem 3 on this single concrete MDP,
  plus explicit non-degeneracy checks (`appK_nondegenerate`).

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Appendix K (`\label{sec:implementation_details}`, L2661–2689).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

/-! ### Appendix K MDP parameters, cost, and transition kernel -/

/-- Action standard deviation vector $\sigma = (0.15, 0.15)$ (`main_arxiv.tex` L2675). -/
def appKSigma : Fin 2 → ℝ := fun _ ↦ (3 : ℝ) / 20

theorem appKSigma_pos (i : Fin 2) : 0 < appKSigma i := by
  dsimp only [appKSigma]
  norm_num

/-- Projection radius $\mathrm{R} = \sqrt{|S| M} = \sqrt{2 \cdot 2} = 2$ (L2675). -/
def appKRadius : ℝ := 2

/-- Initial actor parameter $w_0 = 0 \in \mathfrak{B}(2)$. -/
def appKW₀ : EuclideanSpace ℝ (Fin 4) := 0

theorem appKW₀_mem : appKW₀ ∈ paramBall 4 appKRadius := by
  simp [appKW₀, appKRadius]

/-- Replay EMA weight $\chi = 1$ (L2688). -/
def appKChi : ℝ := 1

/-- Actor step size $h = 0.01$ (L2688). -/
def appKStep : ℝ := (1 : ℝ) / 100

/-- State-dependent linear scale $f(s) = -\frac{2}{5} + \frac{4}{5} \frac{s}{|S|-1}$ for $|S| = 2$
(`main_arxiv.tex` L2662). -/
def appKScale (s : Fin 2) : ℝ := -(2 : ℝ) / 5 + (4 : ℝ) / 5 * (s.val : ℝ)

/-- Target action vector $g(s) = f(s)(1, -1/2) \in \mathbb{R}^2$ (`main_arxiv.tex` L2662). -/
def appKTargetVec (s : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![appKScale s, -(appKScale s) / 2]

/-- Raw Appendix K cost function (`main_arxiv.tex` Eq. (2664)):
$c(s, a) = \frac{1}{10}|a - g(s)|_2^2 + \frac{3}{100}(a_0 - a_1)^2 + \frac{3}{10} s$. -/
def appKCostFn (sa : Fin 2 × ActionSpace 2) : ℝ :=
  (1 : ℝ) / 10 * ‖sa.2.1 - appKTargetVec sa.1‖ ^ 2 +
    (3 : ℝ) / 100 * (sa.2.1.ofLp 0 - sa.2.1.ofLp 1) ^ 2 +
    (3 : ℝ) / 10 * (sa.1.val : ℝ)

private lemma appKCostFn_bounds (sa : Fin 2 × ActionSpace 2) :
    0 ≤ appKCostFn sa ∧ appKCostFn sa ≤ 1 := by
  have ha0 : |sa.2.1.ofLp 0| < 1 := abs_coord_lt_one sa.2 0
  have ha1 : |sa.2.1.ofLp 1| < 1 := abs_coord_lt_one sa.2 1
  obtain ⟨ha0_lo, ha0_hi⟩ := abs_lt.mp ha0
  obtain ⟨ha1_lo, ha1_hi⟩ := abs_lt.mp ha1
  have hnorm_sq : ‖sa.2.1 - appKTargetVec sa.1‖ ^ 2 =
      (sa.2.1.ofLp 0 - appKScale sa.1) ^ 2 +
        (sa.2.1.ofLp 1 - (-(appKScale sa.1) / 2)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [appKTargetVec]
  have hsv : sa.1.val = 0 ∨ sa.1.val = 1 := by omega
  have hf : |appKScale sa.1| ≤ 2 / 5 := by
    rcases hsv with h | h <;> simp [appKScale, h] <;> norm_num
  obtain ⟨hf_lo, hf_hi⟩ := abs_le.mp hf
  have hdiff0 : (sa.2.1.ofLp 0 - appKScale sa.1) ^ 2 ≤ (7 / 5 : ℝ) ^ 2 := by
    have h1 : -(7 / 5 : ℝ) ≤ sa.2.1.ofLp 0 - appKScale sa.1 := by linarith
    have h2 : sa.2.1.ofLp 0 - appKScale sa.1 ≤ 7 / 5 := by linarith
    nlinarith
  have hdiff1 : (sa.2.1.ofLp 1 - (-(appKScale sa.1) / 2)) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by
    have h1 : -(6 / 5 : ℝ) ≤ sa.2.1.ofLp 1 - (-(appKScale sa.1) / 2) := by linarith
    have h2 : sa.2.1.ofLp 1 - (-(appKScale sa.1) / 2) ≤ 6 / 5 := by linarith
    nlinarith
  have hdiffa : (sa.2.1.ofLp 0 - sa.2.1.ofLp 1) ^ 2 ≤ 4 := by
    have h1 : -(2 : ℝ) ≤ sa.2.1.ofLp 0 - sa.2.1.ofLp 1 := by linarith
    have h2 : sa.2.1.ofLp 0 - sa.2.1.ofLp 1 ≤ 2 := by linarith
    nlinarith
  have hs_le : (sa.1.val : ℝ) ≤ 1 := by rcases hsv with h | h <;> simp [h]
  have hs_nn : 0 ≤ (sa.1.val : ℝ) := Nat.cast_nonneg _
  dsimp only [appKCostFn]
  rw [hnorm_sq]
  constructor <;> nlinarith

/-- Bounded Borel cost function $c \in B_b(S \times A)$ for the Appendix K MDP. -/
def appKCost : BoundedBorelMap (Fin 2 × ActionSpace 2) ℝ :=
  BoundedBorelMap.ofFunction appKCostFn
    (by
      have hcont : Continuous appKCostFn := by
        unfold appKCostFn
        have h1 : Continuous fun sa : Fin 2 × ActionSpace 2 ↦ sa.2.1 :=
          continuous_subtype_val.comp continuous_snd
        have h2 : Continuous fun sa : Fin 2 × ActionSpace 2 ↦ appKTargetVec sa.1 :=
          (continuous_of_discreteTopology : Continuous appKTargetVec).comp continuous_fst
        have h3 : Continuous fun sa : Fin 2 × ActionSpace 2 ↦ (sa.1.val : ℝ) :=
          (continuous_of_discreteTopology : Continuous fun s : Fin 2 ↦ (s.val : ℝ)).comp
            continuous_fst
        have h4 : Continuous fun sa : Fin 2 × ActionSpace 2 ↦ sa.2.1.ofLp 0 :=
          (PiLp.continuous_apply 2 _ 0).comp h1
        have h5 : Continuous fun sa : Fin 2 × ActionSpace 2 ↦ sa.2.1.ofLp 1 :=
          (PiLp.continuous_apply 2 _ 1).comp h1
        fun_prop
      exact hcont.measurable)
    ⟨1, zero_le_one, fun sa ↦ by
      obtain ⟨h0, h1⟩ := appKCostFn_bounds sa
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1⟩

@[simp]
theorem appKCost_apply (sa : Fin 2 × ActionSpace 2) : appKCost sa = appKCostFn sa :=
  BoundedBorelMap.ofFunction_apply _ _ _ sa

theorem norm_appKCost_le_one : ‖appKCost‖ ≤ 1 :=
  (BoundedBorelMap.norm_le zero_le_one).mpr fun sa ↦ by
    obtain ⟨h0, h1⟩ := appKCostFn_bounds sa
    rw [appKCost_apply, Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1

/-- Action coordinate average $\bar{a} = \frac{1}{2}(a_0 + a_1)$. -/
def appKActionMean (a : ActionSpace 2) : ℝ :=
  (a.1.ofLp 0 + a.1.ofLp 1) / 2

/-- Transition probability weights $P(s' \mid s, a)$ (`main_arxiv.tex` Eq. (2667)–(2673))
with $|S| = 2$, $s^+ = 1$, $s^- = 0$. -/
def appKTransProb (sa : Fin 2 × ActionSpace 2) (s' : Fin 2) : ℝ :=
  (1 : ℝ) / 20 + (9 : ℝ) / 10 *
    (if s' = 1 then (1 + appKActionMean sa.2) / 2 else (1 - appKActionMean sa.2) / 2)

private lemma appKTransProb_nonneg (sa : Fin 2 × ActionSpace 2) (s' : Fin 2) :
    0 ≤ appKTransProb sa s' := by
  have ha0 := abs_lt.mp (abs_coord_lt_one sa.2 0)
  have ha1 := abs_lt.mp (abs_coord_lt_one sa.2 1)
  have hmean : -1 < appKActionMean sa.2 ∧ appKActionMean sa.2 < 1 := by
    dsimp only [appKActionMean]
    constructor <;> linarith
  dsimp only [appKTransProb]
  split_ifs <;> linarith

private lemma appKTransProb_sum_eq_one (sa : Fin 2 × ActionSpace 2) :
    appKTransProb sa 0 + appKTransProb sa 1 = 1 := by
  simp only [appKTransProb, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
  ring

private lemma measurable_appKTransProb (s' : Fin 2) :
    Measurable fun sa : Fin 2 × ActionSpace 2 ↦ appKTransProb sa s' := by
  have h1 : Continuous fun sa : Fin 2 × ActionSpace 2 ↦ sa.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hmean : Continuous fun sa : Fin 2 × ActionSpace 2 ↦ appKActionMean sa.2 := by
    unfold appKActionMean
    have h0 : Continuous fun sa : Fin 2 × ActionSpace 2 ↦ sa.2.1.ofLp 0 :=
      (PiLp.continuous_apply 2 _ 0).comp h1
    have h1' : Continuous fun sa : Fin 2 × ActionSpace 2 ↦ sa.2.1.ofLp 1 :=
      (PiLp.continuous_apply 2 _ 1).comp h1
    fun_prop
  have hcont : Continuous fun sa : Fin 2 × ActionSpace 2 ↦ appKTransProb sa s' := by
    unfold appKTransProb
    split_ifs <;> fun_prop
  exact hcont.measurable

/-- Appendix K transition Markov kernel $P(\cdot \mid s, a)$ on `Fin 2`. -/
def appKTrans : Kernel (Fin 2 × ActionSpace 2) (Fin 2) where
  toFun sa :=
    ENNReal.ofReal (appKTransProb sa 0) • Measure.dirac 0 +
      ENNReal.ofReal (appKTransProb sa 1) • Measure.dirac 1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hB]
    exact ((ENNReal.measurable_ofReal.comp (measurable_appKTransProb 0)).mul_const _).add
      ((ENNReal.measurable_ofReal.comp (measurable_appKTransProb 1)).mul_const _)

theorem isMarkovKernel_appKTrans : IsMarkovKernel appKTrans where
  isProbabilityMeasure sa := by
    constructor
    change (ENNReal.ofReal (appKTransProb sa 0) • Measure.dirac (0 : Fin 2) +
      ENNReal.ofReal (appKTransProb sa 1) • Measure.dirac (1 : Fin 2)) univ = 1
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (appKTransProb_nonneg sa 0) (appKTransProb_nonneg sa 1),
      appKTransProb_sum_eq_one sa, ENNReal.ofReal_one]

/-- Complete Appendix K entropy-regularized MDP with $\gamma = 0.9$ and $\tau = 1$
(`main_arxiv.tex` L2661–2688). -/
def appKMDP : EntropyRegMDP (Fin 2) 2 where
  P := appKTrans
  isMarkov_P := isMarkovKernel_appKTrans
  cost := appKCost
  discount := (9 : ℝ) / 10
  discount_pos := by norm_num
  discount_lt_one := by norm_num
  tau := 1
  tau_pos := one_pos

/-! ### Initial distribution, tabular feature map, and standing assumptions -/

/-- Uniform initial state distribution $\rho(s) = 1 / |S| = 1/2$ on `Fin 2`. -/
def appKRho : Measure (Fin 2) :=
  ((2 : ℝ≥0∞)⁻¹) • Measure.count

theorem isProbabilityMeasure_appKRho : IsProbabilityMeasure appKRho where
  measure_univ := by
    have hcnt : (Measure.count (univ : Set (Fin 2))) = 2 := by simp
    rw [appKRho, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hcnt,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Tabular feature map $x(s) = e_s \otimes I_2 \in \mathbb{R}^{4 \times 2}$ (`L2675`). -/
def appKFeatures (s : Fin 2) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = 2 * s.val + j.val then 1 else 0

private lemma actorMean_appKFeatures_ofLp (v : EuclideanSpace ℝ (Fin 4)) (s j : Fin 2) :
    (actorMean appKFeatures v s).ofLp j =
      v.ofLp ⟨2 * s.val + j.val, by omega⟩ := by
  rw [actorMean_ofLp]
  have hid : ∀ i : Fin 4, appKFeatures s i j * v.ofLp i =
      if i = ⟨2 * s.val + j.val, by omega⟩ then v.ofLp i else 0 := fun i ↦ by
    dsimp only [appKFeatures, Matrix.of_apply]
    by_cases h : i.val = 2 * s.val + j.val
    · have hi : i = ⟨2 * s.val + j.val, by omega⟩ := Fin.ext h
      simp [hi]
    · have hi : i ≠ ⟨2 * s.val + j.val, by omega⟩ := fun hc ↦ h (congrArg Fin.val hc)
      simp [h, hi]
  simp_rw [hid, Finset.sum_ite_eq']
  simp

private lemma norm_sq_actorMean_appKFeatures (v : EuclideanSpace ℝ (Fin 4)) (s : Fin 2) :
    ‖actorMean appKFeatures v s‖ ^ 2 =
      (v.ofLp ⟨2 * s.val, by omega⟩) ^ 2 + (v.ofLp ⟨2 * s.val + 1, by omega⟩) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, actorMean_appKFeatures_ofLp,
    actorMean_appKFeatures_ofLp]
  rfl

/-- `appKFeatures` satisfies `IsBoundedFeatureMap` (`|x(s)|_{op} ≤ 1`). -/
theorem isBoundedFeatureMap_appKFeatures : IsBoundedFeatureMap appKFeatures := by
  refine isBoundedFeatureMap_iff.mpr
    ⟨(continuous_of_discreteTopology : Continuous appKFeatures).measurable, fun s ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hle : ‖actorMean appKFeatures v s‖ ≤ ‖v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg v)
    rw [norm_sq_actorMean_appKFeatures, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    fin_cases s <;> simp <;> nlinarith
  simpa only [actorMean_def, LinearMap.coe_toContinuousLinearMap'] using hle

/-- Exact feature covariance quadratic form $\langle v, (\int x(s)x(s)^\top \rho(ds)) v \rangle
= \frac{1}{2} |v|_2^2$, proving $\lambda_P \ge 1/2$ (`HasPosFeatureEigenvalue`). -/
theorem appKFeatures_minEig_ge :
    (1 / 2 : ℝ) ≤ featureMinEigenvalue appKFeatures appKRho := by
  let _ := isProbabilityMeasure_appKRho
  rw [featureMinEigenvalue_def]
  refine le_symmMinEigenvalue_of_forall_inner (isHermitian_featureCovMatrix _ _) fun v ↦ ?_
  rw [inner_featureCovMatrix_eq_integral isBoundedFeatureMap_appKFeatures appKRho v, appKRho,
    integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, integral_count _,
    Fin.sum_univ_two, norm_sq_actorMean_appKFeatures,
    norm_sq_actorMean_appKFeatures, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp
  ring_nf
  exact le_rfl

theorem hasPosFeatureEigenvalue_appKFeatures :
    HasPosFeatureEigenvalue appKFeatures appKRho :=
  hasPosFeatureEigenvalue_iff.mpr (lt_of_lt_of_le (by norm_num) appKFeatures_minEig_ge)

/-- Assumption 2 (`HasOccupancyConcentrability`) on `appKMDP` with uniform $\rho$ and $A_2 = 2$. -/
theorem hasOccupancyConcentrability_appKMDP :
    HasOccupancyConcentrability appKMDP (optPolicy appKMDP) appKRho 2 := by
  let _ := isProbabilityMeasure_appKRho
  set μ := occMeasure appKMDP (optPolicy appKMDP) appKRho
  let _ : IsProbabilityMeasure μ := inferInstance
  have hac : μ ≪ appKRho := Measure.AbsolutelyContinuous.mk fun B _ hρB ↦ by
    have hcount : Measure.count B = 0 := by
      rw [appKRho, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hρB
      exact (mul_eq_zero.mp hρB).resolve_left (by norm_num)
    have hB_empty : B = ∅ := by
      by_contra hne
      obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have h1 : (1 : ℝ≥0∞) ≤ Measure.count B := by
        simpa using measure_mono (μ := Measure.count) (Set.singleton_subset_iff.mpr hs)
      rw [hcount] at h1
      exact absurd h1 (by norm_num)
    simp [hB_empty]
  have hrn_le : ∀ s : Fin 2, (μ.rnDeriv appKRho s).toReal ≤ 2 := by
    intro s
    have hsing : (appKRho.withDensity (μ.rnDeriv appKRho)) {s} = μ {s} := by
      rw [Measure.withDensity_rnDeriv_eq μ appKRho hac]
    rw [withDensity_apply _ (MeasurableSet.singleton s), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac' _ (Measure.measurable_rnDeriv _ _),
      smul_eq_mul] at hsing
    have hρs : appKRho {s} = (2 : ℝ≥0∞)⁻¹ := by
      rw [appKRho, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_singleton s,
        mul_one]
    have hle1 : μ.rnDeriv appKRho s * (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
      rw [← hρs, mul_comm, hsing]
      exact (measure_mono (Set.subset_univ {s})).trans_eq measure_univ
    have hle2 : μ.rnDeriv appKRho s ≤ 2 := by
      calc μ.rnDeriv appKRho s
          = (μ.rnDeriv appKRho s * (2 : ℝ≥0∞)⁻¹) * 2 := by
            rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
        _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right hle1 zero_le
        _ = 2 := one_mul 2
    exact (ENNReal.toReal_mono (by norm_num) hle2).trans_eq (by norm_num)
  have hmem : MemLp (fun s ↦ (μ.rnDeriv appKRho s).toReal) 2 appKRho :=
    MemLp.of_bound (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable 2
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact hrn_le s)
  have hL2 : √(∫ s, ((μ.rnDeriv appKRho s).toReal) ^ 2 ∂appKRho) ≤ 2 := by
    have hint : Integrable (fun s ↦ ((μ.rnDeriv appKRho s).toReal) ^ 2) appKRho :=
      (memLp_two_iff_integrable_sq
        (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable).mp hmem
    have hle4 : ∫ s, ((μ.rnDeriv appKRho s).toReal) ^ 2 ∂appKRho ≤
        ∫ _ : Fin 2, (4 : ℝ) ∂appKRho :=
      integral_mono hint (integrable_const _) fun s ↦ by
        have h0 := ENNReal.toReal_nonneg (a := μ.rnDeriv appKRho s)
        have h2 := hrn_le s
        nlinarith
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle4
    calc √(∫ s, ((μ.rnDeriv appKRho s).toReal) ^ 2 ∂appKRho)
        ≤ √4 := Real.sqrt_le_sqrt hle4
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact hasOccupancyConcentrability_iff.mpr ⟨by norm_num, hac, hmem, hL2⟩

/-! ### Appendix K linear Fourier critic and curvature / oracle verification -/

/-- Constant spatial basis $\phi_j(s) = 1$ on `Fin 2`. -/
def appKPhi : Fin 4 → BoundedBorelMap (Fin 2) ℝ :=
  fun _ ↦ BoundedBorelMap.const 1

/-- Frequency norm parameters $r = (0.6, 0.8, 1.0, 1.2)$ (`main_arxiv.tex` L2684). -/
def appKFreqR : Fin 4 → ℝ := ![3 / 5, 4 / 5, 1, 6 / 5]

/-- Frequency vectors $\omega_j = \frac{r_j}{\sqrt{2}} (1, 1) \in \mathbb{R}^2$ (L2684). -/
def appKOmega (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (appKFreqR j / √2) • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

/-- Fourier weights $\alpha = (0.55, 0.20, 0.15, 0.10)$ (`main_arxiv.tex` L2684). -/
def appKAlpha : Fin 4 → ℝ := ![11 / 20, 1 / 5, 3 / 20, 1 / 10]

/-- Coefficient sequence $\theta_j^n = \frac{1}{10} \alpha_j$. -/
def appKTheta : ℕ → EuclideanSpace ℝ (Fin 4) :=
  fun _ ↦ WithLp.toLp 2 fun j : Fin 4 ↦ (1 : ℝ) / 10 * appKAlpha j

/-- Non-zero Appendix K linear Fourier critic $\widehat{Q}^n(s, a) =
\sum_{j=1}^4 \theta_j^n \cos\langle \omega_j, a \rangle$. -/
def appKFourierCritic : ℕ → BoundedBorelMap (Fin 2 × ActionSpace 2) ℝ :=
  fourierCritic appKPhi appKOmega appKTheta

/-- Uniform critic norm bound $\widehat{Q}_{\max} = 1/10$. -/
def appKQMax : ℝ := 1 / 10

/-- Uniform critic approximation error bound $\varepsilon_{\mathrm{crit}} =
\frac{1}{10} + 10(1 + \frac{9}{10} K_{\Sigma, 2})$ covering all policies $\pi_w$ with
$w \in \mathfrak{B}(2)$. -/
def appKEpsCrit : ℝ :=
  (1 : ℝ) / 10 + 10 * (1 + (9 : ℝ) / 10 * entropyLowerBound 2 appKSigma 2)

private lemma norm_appKOmega (j : Fin 4) : ‖appKOmega j‖ = appKFreqR j := by
  have hr : 0 ≤ appKFreqR j := by fin_cases j <;> norm_num [appKFreqR]
  have h1 : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ = √2 := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [appKOmega, norm_smul, Real.norm_of_nonneg (div_nonneg hr (Real.sqrt_nonneg 2)), h1,
    div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]

private lemma sqrt_sum_freq_lt_six :
    √(∑ j : Fin 4, (‖appKOmega j‖ ^ 2 + 2 * ‖appKOmega j‖) ^ 2) < 6 := by
  simp_rw [norm_appKOmega]
  rw [Fin.sum_univ_four]
  have hnum : (appKFreqR 0 ^ 2 + 2 * appKFreqR 0) ^ 2 +
      (appKFreqR 1 ^ 2 + 2 * appKFreqR 1) ^ 2 +
      (appKFreqR 2 ^ 2 + 2 * appKFreqR 2) ^ 2 +
      (appKFreqR 3 ^ 2 + 2 * appKFreqR 3) ^ 2 < 6 ^ 2 := by
    norm_num [appKFreqR]
  exact Real.sqrt_lt' (by norm_num) |>.mpr hnum

private lemma norm_appKTheta_le (n : ℕ) : ‖appKTheta n‖ ≤ 1 / 10 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  norm_num [appKTheta, appKAlpha]

private lemma norm_appKFourierCritic_le (n : ℕ) : ‖appKFourierCritic n‖ ≤ appKQMax := by
  refine (BoundedBorelMap.norm_le (by norm_num [appKQMax])).mpr fun sa ↦ ?_
  rw [Real.norm_eq_abs, appKFourierCritic, fourierCritic_apply]
  calc |∑ j : Fin 4, (appKTheta n).ofLp j * (appKPhi j sa.1 * Real.cos ⟪appKOmega j, sa.2.1⟫)|
      ≤ ∑ j : Fin 4,
          |(appKTheta n).ofLp j * (appKPhi j sa.1 * Real.cos ⟪appKOmega j, sa.2.1⟫)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 4, (1 : ℝ) / 10 * appKAlpha j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hα : 0 ≤ appKAlpha j := by fin_cases j <;> norm_num [appKAlpha]
        have hth : |(appKTheta n).ofLp j| = (1 : ℝ) / 10 * appKAlpha j := by
          dsimp only [appKTheta]
          rw [abs_of_nonneg (mul_nonneg (by norm_num) hα)]
        have hphi : |appKPhi j sa.1| = 1 := by simp [appKPhi]
        rw [abs_mul, abs_mul, hth, hphi, one_mul]
        exact mul_le_of_le_one_right (mul_nonneg (by norm_num) hα) (Real.abs_cos_le_one _)
    _ = appKQMax := by
        rw [Fin.sum_univ_four]
        norm_num [appKAlpha, appKQMax]

theorem isC2OnAction_appKFourierCritic (k : ℕ) (s : Fin 2) :
    IsC2OnAction (fun a ↦ appKFourierCritic k (s, a)) :=
  isC2OnAction_fourierCritic appKPhi appKOmega appKTheta k s

theorem hasBoundedCriticCurvature_appKFourierCritic :
    HasBoundedCriticCurvature appKFourierCritic :=
  hasBoundedCriticCurvature_fourierCritic
    (fun j s ↦ by simp [appKPhi]) appKOmega norm_appKTheta_le

theorem criticCurvatureSup_appKFourierCritic_lt :
    criticCurvatureSup appKFourierCritic ≤ 3 / 5 ∧
      criticCurvatureSup appKFourierCritic / 2 < appKMDP.tau := by
  have hle := criticCurvatureSup_fourierCritic_le (φ := appKPhi) (ω := appKOmega)
    (fun j s ↦ by simp [appKPhi]) (by norm_num : (0 : ℝ) ≤ 1 / 10) norm_appKTheta_le
  have hlt : criticCurvatureSup appKFourierCritic ≤ 3 / 5 := by
    calc criticCurvatureSup appKFourierCritic
        ≤ (1 / 10 : ℝ) * √(∑ j : Fin 4, (‖appKOmega j‖ ^ 2 + 2 * ‖appKOmega j‖) ^ 2) := hle
      _ ≤ (1 / 10 : ℝ) * 6 := mul_le_mul_of_nonneg_left sqrt_sum_freq_lt_six.le (by norm_num)
      _ = 3 / 5 := by norm_num
  exact ⟨hlt, by dsimp only [appKMDP]; linarith⟩

theorem appKStep_lt_curv :
    appKStep < appKMDP.tau / (2 * appKMDP.tau + criticCurvatureSup appKFourierCritic) := by
  have h1 := criticCurvatureSup_appKFourierCritic_lt.1
  have hnn : 0 ≤ criticCurvatureSup appKFourierCritic :=
    criticCurvatureSup_nonneg hasBoundedCriticCurvature_appKFourierCritic
  have hden : 0 < 2 * appKMDP.tau + criticCurvatureSup appKFourierCritic := by
    dsimp only [appKMDP]; linarith
  refine (lt_div_iff₀ hden).mpr ?_
  dsimp only [appKStep, appKMDP]
  linarith

/-- Zero action $0 \in A = (-1, 1)^2$ in the Appendix K action space. -/
def appKZeroAction : ActionSpace 2 :=
  vecTanh 0

private lemma appKZeroAction_coe : (appKZeroAction : EuclideanSpace ℝ (Fin 2)) = 0 := by
  ext i
  simp [appKZeroAction]

/-- Strict positivity $0 < R_{\widehat{Q}}$ for the Appendix K Fourier critic, witnessing
non-trivial quadratic action curvature. -/
theorem criticCurvatureSup_appKFourierCritic_pos :
    0 < criticCurvatureSup appKFourierCritic := by
  let f : ActionSpace 2 → ℝ := fun a ↦ appKFourierCritic 0 (0, a)
  let G : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ∑ j : Fin 4, (appKTheta 0).ofLp j * Real.cos ⟪appKOmega j, x⟫
  have heq_nhds : ∀ y ∈ ActionBox 2, extendActionFn f =ᶠ[𝓝 y] G := fun y hy ↦ by
    filter_upwards [(isOpen_actionBox 2).mem_nhds hy] with x hx
    rw [extendActionFn_coe f ⟨x, hx⟩]
    simp [f, appKFourierCritic, fourierCritic_apply, appKPhi, G]
  have hG1 : ∀ x, HasFDerivAt G
      (∑ j : Fin 4, (-(appKTheta 0).ofLp j * Real.sin ⟪appKOmega j, x⟫) •
        innerSL ℝ (appKOmega j)) x := fun x ↦ by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 4)), HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (appKTheta 0).ofLp j * Real.cos ⟪appKOmega j, y⟫)
        ((-(appKTheta 0).ofLp j * Real.sin ⟪appKOmega j, x⟫) • innerSL ℝ (appKOmega j)) x := by
      intro j _
      have hc := (Real.hasDerivAt_cos ⟪appKOmega j, x⟫).comp_hasFDerivAt x
        (innerSL ℝ (appKOmega j)).hasFDerivAt
      refine (hc.const_mul ((appKTheta 0).ofLp j)).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    exact HasFDerivAt.fun_sum hterm
  have hf1_nhds :
      (fun x ↦ fderiv ℝ (extendActionFn f) x (EuclideanSpace.single (0 : Fin 2) 1)) =ᶠ[𝓝
          (0 : EuclideanSpace ℝ (Fin 2))]
        fun x ↦ ∑ j : Fin 4, -(appKTheta 0).ofLp j * Real.sin ⟪appKOmega j, x⟫ *
          (appKOmega j).ofLp 0 := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ActionBox 2 := by
      rw [← appKZeroAction_coe]
      exact appKZeroAction.2
    filter_upwards [(isOpen_actionBox 2).mem_nhds h0_mem] with x hx
    rw [(heq_nhds x hx).fderiv_eq, (hG1 x).fderiv]
    simp [smul_eq_mul, EuclideanSpace.inner_single_right]
  have hG2 : HasFDerivAt
      (fun x ↦ ∑ j : Fin 4, -(appKTheta 0).ofLp j * Real.sin ⟪appKOmega j, x⟫ *
        (appKOmega j).ofLp 0)
      (∑ j : Fin 4, (-(appKTheta 0).ofLp j * (appKOmega j).ofLp 0 *
        Real.cos ⟪appKOmega j, 0⟫) • innerSL ℝ (appKOmega j)) 0 := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hs := (Real.hasDerivAt_sin ⟪appKOmega j, (0 : EuclideanSpace ℝ (Fin 2))⟫).comp_hasFDerivAt
      (0 : EuclideanSpace ℝ (Fin 2)) (innerSL ℝ (appKOmega j)).hasFDerivAt
    have hmul := ((hs.const_mul (-(appKTheta 0).ofLp j)).mul_const ((appKOmega j).ofLp 0))
    refine hmul.congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hhess0 : actionHessian f appKZeroAction 0 0 =
      ∑ j : Fin 4, -(appKTheta 0).ofLp j * ((appKOmega j).ofLp 0) ^ 2 := by
    rw [actionHessian_apply]
    rw [appKZeroAction_coe, hf1_nhds.fderiv_eq, hG2.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
      inner_zero_right, Real.cos_zero, mul_one, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hL00 : legendreDiffOp f appKZeroAction 0 0 =
      ∑ j : Fin 4, -(appKTheta 0).ofLp j * ((appKOmega j).ofLp 0) ^ 2 := by
    simp [legendreDiffOp_apply, appKZeroAction_coe, hhess0]
  have hL00_neg : legendreDiffOp f appKZeroAction 0 0 < 0 := by
    rw [hL00, Fin.sum_univ_four]
    have hom : ∀ j : Fin 4, (appKOmega j).ofLp 0 = appKFreqR j / √2 := fun j ↦ by
      simp [appKOmega]
    simp_rw [hom, div_pow, Real.sq_sqrt zero_le_two]
    norm_num [appKTheta, appKAlpha, appKFreqR]
  have hop_pos : 0 < euclMatrixOpNorm (legendreDiffOp f appKZeroAction) := by
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hv0 : |legendreDiffOp f appKZeroAction 0 0| ≤
        ‖(Matrix.toEuclideanLin (legendreDiffOp f appKZeroAction)).toContinuousLinearMap e0‖ := by
      have hcoord :
          ((Matrix.toEuclideanLin (legendreDiffOp f appKZeroAction)).toContinuousLinearMap
            e0).ofLp 0 = legendreDiffOp f appKZeroAction 0 0 := by
        simp [e0, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      calc |legendreDiffOp f appKZeroAction 0 0|
          = ‖((Matrix.toEuclideanLin (legendreDiffOp f appKZeroAction)).toContinuousLinearMap
              e0).ofLp 0‖ := by rw [hcoord, Real.norm_eq_abs]
        _ ≤ ‖(Matrix.toEuclideanLin (legendreDiffOp f appKZeroAction)).toContinuousLinearMap
              e0‖ := PiLp.norm_apply_le _ 0
    have hle :=
      (Matrix.toEuclideanLin (legendreDiffOp f appKZeroAction)).toContinuousLinearMap.le_opNorm e0
    rw [he0_norm, mul_one, ← euclMatrixOpNorm_def] at hle
    exact (abs_pos.mpr hL00_neg.ne).trans_le (hv0.trans hle)
  exact hop_pos.trans_le
    (euclMatrixOpNorm_legendreDiffOp_le_criticCurvatureSup
      hasBoundedCriticCurvature_appKFourierCritic 0 0 appKZeroAction)

private lemma abs_qValueFn_actorPolicy_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ} (hx : IsBoundedFeatureMap x)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {R : ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ paramBall d R) (sa : S × ActionSpace M) :
    |qValueFn mdp (actorPolicy x (isBoundedFeatureMap_iff.mp hx).1 σ w) sa| ≤
      (‖mdp.cost‖ + mdp.discount * mdp.tau * entropyLowerBound M σ R) / (1 - mdp.discount) := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  let π := actorPolicy x hx_meas σ w
  have hπ := hasBoundedActionEntropy_actorPolicy hx hσ hw
  let V := valueFnBorelMap mdp π hπ
  have hR : 0 ≤ R := (norm_nonneg w).trans (mem_closedBall_zero_iff.mp hw)
  have hK_nn : 0 ≤ entropyLowerBound M σ R := entropyLowerBound_nonneg hσ hR
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  have hQ_bound : ∀ sa' : S × ActionSpace M,
      |qValueFn mdp π sa'| ≤ ‖mdp.cost‖ + mdp.discount * ‖V‖ := by
    intro sa'
    rw [qValueFn_def]
    have hc : |mdp.cost sa'| ≤ ‖mdp.cost‖ := mdp.cost.norm_coe_le_norm sa'
    have hV : |∫ s', valueFn mdp π s' ∂(mdp.P sa')| ≤ ‖V‖ := by
      have heq : (∫ s', valueFn mdp π s' ∂(mdp.P sa')) = ∫ s', V s' ∂(mdp.P sa') :=
        integral_congr_ae (Eventually.of_forall fun s' ↦ (valueFnBorelMap_apply mdp π hπ s').symm)
      rw [heq]
      have hle := norm_integral_le_of_norm_le_const (μ := mdp.P sa') (C := ‖V‖)
        (Eventually.of_forall fun s' ↦ V.norm_coe_le_norm s')
      simpa [Real.norm_eq_abs, probReal_univ, mul_one] using hle
    calc |mdp.cost sa' + mdp.discount * ∫ s', valueFn mdp π s' ∂(mdp.P sa')|
        ≤ |mdp.cost sa'| + |mdp.discount * ∫ s', valueFn mdp π s' ∂(mdp.P sa')| := abs_add_le _ _
      _ = |mdp.cost sa'| + mdp.discount * |∫ s', valueFn mdp π s' ∂(mdp.P sa')| := by
          rw [abs_mul, abs_of_pos mdp.discount_pos]
      _ ≤ ‖mdp.cost‖ + mdp.discount * ‖V‖ :=
          add_le_add hc (mul_le_mul_of_nonneg_left hV mdp.discount_pos.le)
  have hV_norm_le :
      ‖V‖ ≤ (‖mdp.cost‖ + mdp.tau * entropyLowerBound M σ R) / (1 - mdp.discount) := by
    have hpt : ∀ s : S,
        ‖V s‖ ≤ ‖mdp.cost‖ + mdp.tau * entropyLowerBound M σ R + mdp.discount * ‖V‖ := by
      intro s
      rw [Real.norm_eq_abs, valueFnBorelMap_apply, (valueFn_policy_bellman mdp π hπ s).1]
      have hQ_int_bound :
          |∫ a, qValueFn mdp π (s, a) ∂(π s)| ≤ ‖mdp.cost‖ + mdp.discount * ‖V‖ := by
        let Qb := bellmanQMap mdp V
        have hQb_eq : (fun a ↦ qValueFn mdp π (s, a)) = fun a ↦ Qb (s, a) := funext fun a ↦ by
          dsimp only [Qb, V]
          simp [bellmanQMap_apply, qValueFn_def]
        have hi : Integrable (fun a ↦ qValueFn mdp π (s, a)) (π s) := by
          rw [hQb_eq]
          exact ((Qb.compL (Prod.mk s) (measurable_const.prodMk measurable_id)).integrable
            (π s)).congr (Eventually.of_forall fun a ↦ BoundedBorelMap.compL_apply _ _ Qb a)
        calc |∫ a, qValueFn mdp π (s, a) ∂(π s)|
            ≤ ∫ a, |qValueFn mdp π (s, a)| ∂(π s) := abs_integral_le_integral_abs
          _ ≤ ∫ _ : ActionSpace M, (‖mdp.cost‖ + mdp.discount * ‖V‖) ∂(π s) :=
              integral_mono hi.abs (integrable_const _) fun a ↦ hQ_bound (s, a)
          _ = ‖mdp.cost‖ + mdp.discount * ‖V‖ := by
              rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hent : |actionEntropy (π s)| ≤ entropyLowerBound M σ R :=
        abs_actionEntropy_actorPolicy_le hx hσ hw s
      calc |(∫ a, qValueFn mdp π (s, a) ∂(π s)) - mdp.tau * actionEntropy (π s)|
          ≤ |∫ a, qValueFn mdp π (s, a) ∂(π s)| + |mdp.tau * actionEntropy (π s)| :=
            abs_sub _ _
        _ = |∫ a, qValueFn mdp π (s, a) ∂(π s)| + mdp.tau * |actionEntropy (π s)| := by
            rw [abs_mul, abs_of_pos mdp.tau_pos]
        _ ≤ (‖mdp.cost‖ + mdp.discount * ‖V‖) + mdp.tau * entropyLowerBound M σ R :=
            add_le_add hQ_int_bound (mul_le_mul_of_nonneg_left hent mdp.tau_pos.le)
        _ = ‖mdp.cost‖ + mdp.tau * entropyLowerBound M σ R + mdp.discount * ‖V‖ := by ring
    have hbd_nn : 0 ≤ ‖mdp.cost‖ + mdp.tau * entropyLowerBound M σ R + mdp.discount * ‖V‖ :=
      add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg mdp.tau_pos.le hK_nn))
        (mul_nonneg mdp.discount_pos.le (norm_nonneg _))
    have hnorm := (BoundedBorelMap.norm_le hbd_nn).mpr hpt
    exact (le_div_iff₀ h1γ).mpr (by linarith)
  calc |qValueFn mdp π sa|
      ≤ ‖mdp.cost‖ + mdp.discount * ‖V‖ := hQ_bound sa
    _ ≤ ‖mdp.cost‖ + mdp.discount *
          ((‖mdp.cost‖ + mdp.tau * entropyLowerBound M σ R) / (1 - mdp.discount)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hV_norm_le mdp.discount_pos.le)
    _ = (‖mdp.cost‖ + mdp.discount * mdp.tau * entropyLowerBound M σ R) /
          (1 - mdp.discount) := by
        field_simp [h1γ.ne']
        ring

theorem isCriticOracle_appKFourierCritic {lam : ℝ} (_hχ₀ : 0 ≤ appKChi * lam)
    (_hχ₁ : appKChi * lam ≤ 1) :
    let hx_meas := (isBoundedFeatureMap_iff.mp isBoundedFeatureMap_appKFeatures).1
    IsCriticOracle appKMDP
      (fun k ↦ actorPolicy appKFeatures hx_meas appKSigma
        (actorIter appKMDP appKFeatures hx_meas appKSigma appKRadius appKChi lam appKStep appKRho
          appKW₀ appKFourierCritic k))
      appKFourierCritic appKQMax appKEpsCrit := by
  let _ := isProbabilityMeasure_appKRho
  have hx_meas := (isBoundedFeatureMap_iff.mp isBoundedFeatureMap_appKFeatures).1
  have hK_nn : 0 ≤ entropyLowerBound 2 appKSigma 2 :=
    entropyLowerBound_nonneg appKSigma_pos (by norm_num)
  have heps : 0 ≤ appKEpsCrit := by
    dsimp only [appKEpsCrit]; positivity
  refine isCriticOracle_iff.mpr
    ⟨heps, by norm_num [appKQMax], isC2OnAction_appKFourierCritic, norm_appKFourierCritic_le,
      fun k sa ↦ ?_⟩
  have hw_mem : actorIter appKMDP appKFeatures hx_meas appKSigma appKRadius appKChi lam appKStep
      appKRho appKW₀ appKFourierCritic k ∈ paramBall 4 appKRadius := by
    rw [actorIter_def]
    exact projectedSACState_fst_mem_paramBall appKMDP appKFeatures hx_meas appKSigma
      (by norm_num [appKRadius]) appKChi lam appKStep appKRho appKW₀_mem _ k
  have hq := abs_qValueFn_actorPolicy_le appKMDP isBoundedFeatureMap_appKFeatures appKSigma_pos
    hw_mem sa
  have hq_num :
      (‖appKMDP.cost‖ + appKMDP.discount * appKMDP.tau * entropyLowerBound 2 appKSigma 2) /
          (1 - appKMDP.discount) ≤
        10 * (1 + (9 : ℝ) / 10 * entropyLowerBound 2 appKSigma 2) := by
    have hc : ‖appKMDP.cost‖ ≤ 1 := norm_appKCost_le_one
    dsimp only [appKMDP, appKRadius] at hq hc ⊢
    rw [show (1 : ℝ) - 9 / 10 = (10 : ℝ)⁻¹ by norm_num, div_inv_eq_mul, mul_comm _ 10]
    gcongr
    norm_num
  have hQh : |appKFourierCritic k sa| ≤ (1 : ℝ) / 10 :=
    ((appKFourierCritic k).norm_coe_le_norm sa).trans (norm_appKFourierCritic_le k)
  calc |appKFourierCritic k sa - qValueFn appKMDP _ sa|
      ≤ |appKFourierCritic k sa| + |qValueFn appKMDP _ sa| := abs_sub _ _
    _ ≤ (1 : ℝ) / 10 + 10 * (1 + (9 : ℝ) / 10 * entropyLowerBound 2 appKSigma 2) :=
        add_le_add hQh (hq.trans hq_num)

/-! ### Joint instantiation of Theorem 2, Lemma 2, Theorem 1, and Theorem 3 -/

/-- **Theorem 2 witness on Appendix K**: strong convexity, $L$-smoothness, and cocoercivity of
the mirror-descent actor objective for all $n \in \mathbb{N}$ at $\lambda = 1/4$. -/
theorem appK_actorObjective_strongConvex_smooth_cocoercive (n : ℕ) :
    let hx_meas := (isBoundedFeatureMap_iff.mp isBoundedFeatureMap_appKFeatures).1
    let ρn := replayIter appKMDP appKFeatures hx_meas appKSigma appKRadius appKChi (1 / 4)
      appKStep appKRho appKW₀ appKFourierCritic n
    let κ := actorStrongConvexConst appKMDP appKFeatures appKRho appKSigma appKRadius
      appKFourierCritic
    let L := actorSmoothConst appKMDP appKFourierCritic
    let f := fun w ↦ actorObjective appKFeatures hx_meas appKSigma ρn w
      (mirrorTarget appKMDP (1 / 4) appKFourierCritic n)
    StrongConvexOn (paramBall 4 appKRadius) κ f ∧
      TauCeti.HasLipschitzGrad L f (gradient f) ∧
      (∀ {w₁ w₂ : EuclideanSpace ℝ (Fin 4)},
        w₁ ∈ paramBall 4 appKRadius → w₂ ∈ paramBall 4 appKRadius →
        (κ * L / (κ + L)) * ‖w₁ - w₂‖ ^ 2 +
            (1 / (κ + L)) * ‖gradient f w₁ - gradient f w₂‖ ^ 2 ≤
          ⟪gradient f w₁ - gradient f w₂, w₁ - w₂⟫) := by
  let _ := isProbabilityMeasure_appKRho
  have hχ₀ : 0 ≤ appKChi * (1 / 4 : ℝ) := by norm_num [appKChi]
  have hχ₁ : appKChi * (1 / 4 : ℝ) ≤ 1 := by norm_num [appKChi]
  have hlam₀ : 0 < appKMDP.tau * (1 / 4 : ℝ) := by norm_num [appKMDP]
  have hlam₁ : appKMDP.tau * (1 / 4 : ℝ) < 1 := by norm_num [appKMDP]
  refine ⟨strongConvexOn_actorObjective_mirrorTarget appKMDP isBoundedFeatureMap_appKFeatures
      appKSigma_pos appKRadius hχ₀ hχ₁ appKStep appKRho appKW₀ hlam₀ hlam₁
      isC2OnAction_appKFourierCritic hasBoundedCriticCurvature_appKFourierCritic
      criticCurvatureSup_appKFourierCritic_lt.2 n,
    hasLipschitzGrad_actorObjective_mirrorTarget appKMDP isBoundedFeatureMap_appKFeatures
      appKSigma_pos appKRadius hχ₀ hχ₁ appKStep appKRho appKW₀ hlam₀ hlam₁
      isC2OnAction_appKFourierCritic hasBoundedCriticCurvature_appKFourierCritic
      criticCurvatureSup_appKFourierCritic_lt.2 n,
    fun hw₁ hw₂ ↦ cocoerciveOn_actorObjective_mirrorTarget appKMDP isBoundedFeatureMap_appKFeatures
      appKSigma_pos appKRadius hχ₀ hχ₁ appKStep appKRho hasPosFeatureEigenvalue_appKFeatures
      appKW₀ hlam₀ hlam₁ isC2OnAction_appKFourierCritic
      hasBoundedCriticCurvature_appKFourierCritic criticCurvatureSup_appKFourierCritic_lt.2 n
      hw₁ hw₂⟩

/-- **Lemma 2 + Theorem 1 witness on Appendix K** at $\lambda = 1/4$: both actor tracking and
value-gap convergence hold jointly for every horizon $n \ge 1$. -/
theorem appK_tracking_and_conv_1 {n : ℕ} (hn : 1 ≤ n) :
    let hx_meas := (isBoundedFeatureMap_iff.mp isBoundedFeatureMap_appKFeatures).1
    let lam : ℝ := 1 / 4
    let wSeq := fun k ↦ actorIter appKMDP appKFeatures hx_meas appKSigma appKRadius appKChi lam
      appKStep appKRho appKW₀ appKFourierCritic k
    let wStar := fun k ↦ actorMinimizer appKMDP appKFeatures hx_meas appKSigma appKRadius appKChi
      lam appKStep appKRho appKW₀ appKFourierCritic k
    let ρSeq := fun k ↦ replayIter appKMDP appKFeatures hx_meas appKSigma appKRadius appKChi lam
      appKStep appKRho appKW₀ appKFourierCritic k
    let πSeq := mirrorTarget appKMDP lam appKFourierCritic
    ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        √(actorObjective appKFeatures hx_meas appKSigma (ρSeq k) (wSeq k) (πSeq k) -
          actorObjective appKFeatures hx_meas appKSigma (ρSeq k) (wStar k) (πSeq k)) ≤
      actorTrackingConst appKMDP appKFeatures appKRho appKSigma appKRadius appKChi appKQMax
          appKFourierCritic *
        (1 / (appKStep * (n : ℝ)) + lam / appKStep ^ 2) ^ ((1 : ℝ) / 4)) ∧
    ((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun r ↦ expectedValue appKMDP (actorPolicy appKFeatures hx_meas appKSigma (wSeq r))
            appKRho -
          expectedValue appKMDP (optPolicy appKMDP) appKRho) ≤
      convFirstBoundConst appKMDP appKRho appKSigma appKRadius appKQMax 2 *
        (lam * (1 / (lam ^ 2 * (n : ℝ)) + 1) +
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            √(actorObjective appKFeatures hx_meas appKSigma (ρSeq k) (wSeq k) (πSeq k) -
              actorObjective appKFeatures hx_meas appKSigma (ρSeq k) (wStar k) (πSeq k)) +
          approxError appKFeatures hx_meas appKSigma appKRadius appKEpsCrit ρSeq πSeq n)) := by
  let _ := isProbabilityMeasure_appKRho
  have hχ₀ : 0 ≤ appKChi * (1 / 4 : ℝ) := by norm_num [appKChi]
  have hχ₁ : appKChi * (1 / 4 : ℝ) ≤ 1 := by norm_num [appKChi]
  have hlam₀ : 0 < appKMDP.tau * (1 / 4 : ℝ) := by norm_num [appKMDP]
  have hlam₁ : appKMDP.tau * (1 / 4 : ℝ) < 1 := by norm_num [appKMDP]
  exact ⟨lemma_actor_tracking appKMDP isBoundedFeatureMap_appKFeatures appKSigma_pos appKW₀_mem
      hχ₀ hχ₁ (by norm_num [appKStep]) appKRho hasPosFeatureEigenvalue_appKFeatures hlam₀ hlam₁
      (by norm_num [appKQMax]) isC2OnAction_appKFourierCritic norm_appKFourierCritic_le
      hasBoundedCriticCurvature_appKFourierCritic criticCurvatureSup_appKFourierCritic_lt.2
      appKStep_lt_curv hn,
    thm_conv_1_explicit appKMDP isBoundedFeatureMap_appKFeatures appKSigma_pos appKW₀_mem
      hχ₀ hχ₁ appKStep appKRho hlam₀ hlam₁ (isCriticOracle_appKFourierCritic hχ₀ hχ₁)
      hasOccupancyConcentrability_appKMDP hn⟩

/-- **Theorem 3 witness on Appendix K**: tuned finite-time
$O(N^{-1/5} + \varepsilon_{\mathrm{approx}}(N))$ value-gap rate for all $N \ge 1$ on
`(appKMDP, appKFeatures, appKRho, appKFourierCritic)`. -/
theorem appK_thm_tuned_convergence_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} (_hN : 1 ≤ N),
      let hx_meas := (isBoundedFeatureMap_iff.mp isBoundedFeatureMap_appKFeatures).1
      let ϑ := min appKMDP.tau⁻¹ appKChi⁻¹
      let lam := ϑ / (2 * (N : ℝ) ^ ((4 : ℝ) / 5))
      let wSeq := fun k ↦ actorIter appKMDP appKFeatures hx_meas appKSigma appKRadius appKChi lam
        appKStep appKRho appKW₀ appKFourierCritic k
      let ρSeq := fun k ↦ replayIter appKMDP appKFeatures hx_meas appKSigma appKRadius appKChi lam
        appKStep appKRho appKW₀ appKFourierCritic k
      let πSeq := mirrorTarget appKMDP lam appKFourierCritic
      (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega))
          (fun r ↦ expectedValue appKMDP (actorPolicy appKFeatures hx_meas appKSigma (wSeq r))
              appKRho -
            expectedValue appKMDP (optPolicy appKMDP) appKRho) ≤
        C * ((N : ℝ) ^ (-(1 : ℝ) / 5) +
          approxError appKFeatures hx_meas appKSigma appKRadius appKEpsCrit ρSeq πSeq N) := by
  let _ := isProbabilityMeasure_appKRho
  refine thm_tuned_convergence_rate appKMDP isBoundedFeatureMap_appKFeatures appKSigma_pos
    appKW₀_mem (by norm_num [appKChi]) (by norm_num [appKStep]) appKRho
    hasPosFeatureEigenvalue_appKFeatures (QMax := appKQMax)
    hasOccupancyConcentrability_appKMDP hasBoundedCriticCurvature_appKFourierCritic
    criticCurvatureSup_appKFourierCritic_lt.2 appKStep_lt_curv (fun N hN ↦ ?_)
  dsimp only
  set ϑ := min appKMDP.tau⁻¹ appKChi⁻¹
  set lam := ϑ / (2 * (N : ℝ) ^ ((4 : ℝ) / 5))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN45 : (1 : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 5) := Real.one_le_rpow hN1 (by norm_num)
  have hϑ_eq : ϑ = 1 := by dsimp only [ϑ, appKMDP, appKChi]; norm_num
  have hlam0 : 0 ≤ appKChi * lam := by
    dsimp only [lam, appKChi]
    rw [hϑ_eq]
    exact mul_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))
  have hlam1 : appKChi * lam ≤ 1 := by
    dsimp only [lam, appKChi]
    rw [hϑ_eq, one_mul, div_le_one (by linarith)]
    linarith
  exact isCriticOracle_appKFourierCritic hlam0 hlam1

/-- Explicit non-degeneracy checks confirming `appKMDP` and `appKFourierCritic` have distinct
state costs, strictly positive feature covariance eigenvalue, and strictly positive critic
curvature. -/
theorem appK_nondegenerate :
    appKMDP.cost (0, appKZeroAction) ≠ appKMDP.cost (1, appKZeroAction) ∧
      0 < featureMinEigenvalue appKFeatures appKRho ∧
      0 < criticCurvatureSup appKFourierCritic := by
  refine ⟨?_, hasPosFeatureEigenvalue_iff.mp hasPosFeatureEigenvalue_appKFeatures,
    criticCurvatureSup_appKFourierCritic_pos⟩
  simp only [appKMDP, appKCost_apply, appKCostFn, appKTargetVec, appKScale, appKZeroAction_coe,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

end Papers.arxiv_2609_35466
