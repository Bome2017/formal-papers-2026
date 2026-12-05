module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.Hemicompact
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.CompactOpen

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Core Kinematics, Crossing Correlators, and Maximally Heavy Regularizations

This module formalizes the foundational kinematic domains, radial and logarithmic coordinate
charts, crossing-symmetric unitary reduced four-point correlators, heavying sequences, good
regularizations, Klein four-group symmetries of classical OPE measures, and coherent-state
correlators and rate functions from Sections 2 and 3 (and Appendix B) of Poland and Rogelberg,
`arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `R2`, `vec2`, `CausalDiamond`, `NonnegQuadrant`, `ClassicalSquare`, `FundamentalDomain`:
  two-dimensional Euclidean carrier and kinematic/spectral domains.
- `rhoStar`, `sStar`, `chiOfRho`, `chiOfRhoComplex`, `rhoHat`, `zOfX`, `rhoOfX`, `xOfRho`,
  `sMap`, `sMax`, `sInv`, `causalDiamondHomeomorph`: self-dual constants, radial-to-cross-ratio
  maps, crossing involution, logarithmic coordinate charts, and $\mathscr{C} \simeq \mathbb{R}^2$.
- `chiralSwap`, `reflR`, `reflChiral`, `KleinFour`, `IsClassicalMeasure`: Klein four-group
  $\mathbf{V}_4$ action on $\mathbb{R}^2$ and $\mathbf{V}_4$-invariant classical measures on
  $\mathcal{D} = [0, \sqrt{2}]^2$.
- `CrossingCorrelator`, `CrossingCorrelator.evalRho`, `CrossingCorrelator.evalX`,
  `CrossingCorrelator.opeMeasureAt`, `CrossingCorrelator.moment`,
  `CrossingCorrelator.rescaledMeasure`, `CrossingCorrelator.charFunRescaled`,
  `CrossingCorrelator.dynFreeEnergy`, `CrossingCorrelator.alphaLocalFreeEnergy`: crossing-symmetric
  unitary correlators at finite dimension $\Delta > 0$ and their OPE observables.
- `HeavyingSequence`, `Regularization`, `IsGoodRegularization`, `IsMaximallyHeavyObservable`:
  heavying correlator sequences, regularizations into metrizable spaces, and accumulation-point
  observables.
- `pullbackMeasure`, `coherentStateCorrelatorX`, `coherentStateCorrelatorTorus`,
  `coherentStateRateFn`: finite-dimension pullback measures, coherent-state correlators, and
  support-function rate functions.

## Source correspondence

- `\label{setup}`, `\label{radialmonomialdecomp}`, `\label{causaldiamond}`, `\label{opemeasures}`,
  `\label{stcrossing}`, `\label{radmonomialdecomp}`: `CausalDiamond`, `NonnegQuadrant`,
  `rhoStar`, `chiOfRho`, `rhoHat`, `rhoOfX`, `xOfRho`, `CrossingCorrelator`,
  `CrossingCorrelator.evalRho`, `CrossingCorrelator.opeMeasureAt`.
- `\label{heavyingsequence}`, `\label{def:regularization}`, `\label{def:goodreg}`,
  `\label{def:ratefn}`, `\label{def:rescaledmeasure}`, `\label{def:alphalocal}`,
  `\label{localratefuncdef}`: `HeavyingSequence`, `Regularization`, `IsGoodRegularization`,
  `IsMaximallyHeavyObservable`, `dynFreeEnergyReg`, `rescaledMeasureReg`,
  `alphaLocalFreeEnergyReg`.
- `\label{classicalmeasures}`, `\label{thm:maxheavy}`: `ClassicalSquare`, `FundamentalDomain`,
  `chiralSwap`, `reflR`, `reflChiral`, `KleinFour`, `IsClassicalMeasure`.
- `\label{coherentstatedecomp}`, `\label{cohstatedecompthm}`, `\label{ratefunctioncompute}`:
  `pullbackMeasure`, `coherentStateCorrelatorX`, `coherentStateCorrelatorTorus`,
  `coherentStateRateFn`.
- `\label{mgfsection}`: `sMap`, `sMax`, `sInv`.
-/

public section

namespace Papers.arxiv_2603_28853

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ContDiff ENNReal

/-! ### 1. Two-dimensional Euclidean carrier and kinematic/spectral domains -/

/-- Canonical two-dimensional Euclidean space $\mathbb{R}^2$ equipped with the $L^2$ inner product
$\langle \boldsymbol{x}, \boldsymbol{y} \rangle = x_0 y_0 + x_1 y_1$. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Explicit constructor for a pair $(a, b) \in \mathbb{R}^2$. -/
noncomputable def vec2 (a b : ℝ) : R2 := !₂[a, b]
theorem vec2_def (a b : ℝ) : vec2 a b = !₂[a, b] := by rfl
@[simp, grind =] theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := by rfl
@[simp, grind =] theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := by rfl
@[simp] theorem vec2_eta (p : R2) : vec2 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
@[simp] theorem vec2_zero_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := by ext i; fin_cases i <;> rfl
@[simp] theorem vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := by ext i; fin_cases i <;> rfl
@[simp] theorem vec2_neg (a b : ℝ) : -vec2 a b = vec2 (-a) (-b) := by ext i; fin_cases i <;> rfl
@[simp] theorem vec2_smul (c a b : ℝ) : c • vec2 a b = vec2 (c * a) (c * b) := by
  ext i; fin_cases i <;> simp [vec2_def]

theorem r2_ext_iff {p q : R2} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
theorem r2_inner_eq (p q : R2) : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
@[simp] theorem inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by simp [r2_inner_eq]
theorem r2_norm_eq (p : R2) : ‖p‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
@[simp] theorem norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  simp [r2_norm_eq]

/-- Continuity of assembling two continuous real-valued functions into `vec2`. -/
theorem Continuous.vec2_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ vec2 (f x) (g x)) := by
  change Continuous (fun x ↦ WithLp.toLp 2 ![f x, g x])
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hf
  · exact hg

/-- The Lorentzian causal diamond $\mathscr{C} = (0, 1)^2 \subset \mathbb{R}^2$. -/
def CausalDiamond : Set R2 := {p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1}
theorem causalDiamond_def :
    CausalDiamond = {p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1} := by rfl
@[simp, grind =] theorem mem_causalDiamond_iff {p : R2} :
    p ∈ CausalDiamond ↔ p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1 := by rfl
theorem isOpen_causalDiamond : IsOpen CausalDiamond :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
theorem causalDiamond_nonempty : CausalDiamond.Nonempty :=
  ⟨vec2 (1 / 2) (1 / 2), by simp; norm_num⟩

/-- The closed non-negative quadrant $\mathbb{R}^2_+ = [0, \infty)^2 \subset \mathbb{R}^2$. -/
def NonnegQuadrant : Set R2 := {p | 0 ≤ p 0 ∧ 0 ≤ p 1}
theorem nonnegQuadrant_def : NonnegQuadrant = {p | 0 ≤ p 0 ∧ 0 ≤ p 1} := by rfl
@[simp, grind =] theorem mem_nonnegQuadrant_iff {p : R2} :
    p ∈ NonnegQuadrant ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 := by rfl
theorem isClosed_nonnegQuadrant : IsClosed NonnegQuadrant :=
  (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 1))
theorem measurableSet_nonnegQuadrant : MeasurableSet NonnegQuadrant :=
  isClosed_nonnegQuadrant.measurableSet
theorem convex_nonnegQuadrant : Convex ℝ NonnegQuadrant := fun _ hp _ hq _ _ ha hb _ ↦
  ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩
theorem measure_compl_nonnegQuadrant_eq_zero_iff {μ : Measure R2} :
    μ NonnegQuadrantᶜ = 0 ↔ μ.support ⊆ NonnegQuadrant :=
  ⟨fun h ↦ Measure.support_subset_of_isClosed isClosed_nonnegQuadrant h,
    fun h ↦ measure_mono_null (Set.compl_subset_compl.mpr h) Measure.measure_compl_support⟩

/-- The classical spectral square $\mathcal{D} = [0, \sqrt{2}]^2 \subset \mathbb{R}^2_+$. -/
def ClassicalSquare : Set R2 :=
  {p | p 0 ∈ Set.Icc 0 (Real.sqrt 2) ∧ p 1 ∈ Set.Icc 0 (Real.sqrt 2)}
theorem classicalSquare_def :
    ClassicalSquare = {p | p 0 ∈ Set.Icc 0 (Real.sqrt 2) ∧ p 1 ∈ Set.Icc 0 (Real.sqrt 2)} := by
  rfl
@[simp, grind =] theorem mem_classicalSquare_iff {p : R2} :
    p ∈ ClassicalSquare ↔
      p 0 ∈ Set.Icc 0 (Real.sqrt 2) ∧ p 1 ∈ Set.Icc 0 (Real.sqrt 2) := by rfl
theorem classicalSquare_subset_nonnegQuadrant : ClassicalSquare ⊆ NonnegQuadrant :=
  fun _ hp ↦ ⟨hp.1.1, hp.2.1⟩
theorem isClosed_classicalSquare : IsClosed ClassicalSquare :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
theorem measurableSet_classicalSquare : MeasurableSet ClassicalSquare :=
  isClosed_classicalSquare.measurableSet

theorem isCompact_classicalSquare : IsCompact ClassicalSquare := by
  apply Metric.isCompact_of_isClosed_isBounded isClosed_classicalSquare
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, r2_norm_eq]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : p 0 ^ 2 ≤ 2 := by nlinarith [hp.1.1, hp.1.2, Real.sqrt_nonneg 2]
  have h1 : p 1 ^ 2 ≤ 2 := by nlinarith [hp.2.1, hp.2.2, Real.sqrt_nonneg 2]
  exact (Real.sqrt_le_sqrt (by linarith : p 0 ^ 2 + p 1 ^ 2 ≤ 2 ^ 2)).trans_eq
    (Real.sqrt_sq (by norm_num))

theorem convex_classicalSquare : Convex ℝ ClassicalSquare := by
  intro p hp q hq a b ha hb hab
  refine ⟨⟨add_nonneg (mul_nonneg ha hp.1.1) (mul_nonneg hb hq.1.1), ?_⟩,
    ⟨add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩⟩
  · exact (by nlinarith [hp.1.2, hq.1.2] : a * p 0 + b * q 0 ≤ (a + b) * Real.sqrt 2).trans_eq
      (by rw [hab, one_mul])
  · exact (by nlinarith [hp.2.2, hq.2.2] : a * p 1 + b * q 1 ≤ (a + b) * Real.sqrt 2).trans_eq
      (by rw [hab, one_mul])

theorem measure_compl_classicalSquare_eq_zero_iff {μ : Measure R2} :
    μ ClassicalSquareᶜ = 0 ↔ μ.support ⊆ ClassicalSquare :=
  ⟨fun h ↦ Measure.support_subset_of_isClosed isClosed_classicalSquare h,
    fun h ↦ measure_mono_null (Set.compl_subset_compl.mpr h) Measure.measure_compl_support⟩

/-! ### 2. Self-dual constants and kinematic coordinate charts -/

/-- Self-dual radial coordinate $\rho_* = 3 - 2\sqrt{2} = (\sqrt{2} - 1)^2$. -/
noncomputable def rhoStar : ℝ := 3 - 2 * Real.sqrt 2
theorem rhoStar_def : rhoStar = 3 - 2 * Real.sqrt 2 := by rfl

private lemma one_lt_sqrt_two : 1 < Real.sqrt 2 :=
  Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem rhoStar_eq_sq : rhoStar = (Real.sqrt 2 - 1) ^ 2 := by
  rw [rhoStar_def]; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); linarith
theorem rhoStar_pos : 0 < rhoStar := rhoStar_eq_sq ▸ sq_pos_of_pos (sub_pos.mpr one_lt_sqrt_two)
theorem rhoStar_lt_one : rhoStar < 1 := by rw [rhoStar_def]; linarith [one_lt_sqrt_two]
theorem rhoStar_mem_Ioo : rhoStar ∈ Set.Ioo 0 1 := ⟨rhoStar_pos, rhoStar_lt_one⟩
theorem rhoStar_ne_zero : rhoStar ≠ 0 := rhoStar_pos.ne'
@[simp] theorem sqrt_rhoStar : Real.sqrt rhoStar = Real.sqrt 2 - 1 := by
  rw [rhoStar_eq_sq, Real.sqrt_sq (sub_nonneg.mpr one_lt_sqrt_two.le)]
theorem rhoStar_inv : rhoStar⁻¹ = 3 + 2 * Real.sqrt 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [rhoStar_def]; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
theorem one_sub_rhoStar : 1 - rhoStar = 2 * (Real.sqrt 2 - 1) := by rw [rhoStar_def]; ring
theorem one_add_rhoStar : 1 + rhoStar = 2 * Real.sqrt 2 * (Real.sqrt 2 - 1) := by
  rw [rhoStar_def]; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
theorem one_sub_div_one_add_rhoStar : (1 - rhoStar) / (1 + rhoStar) = (Real.sqrt 2)⁻¹ := by
  rw [one_sub_rhoStar, one_add_rhoStar]
  have hne : Real.sqrt 2 - 1 ≠ 0 := sub_ne_zero.mpr one_lt_sqrt_two.ne'
  have h2ne : Real.sqrt 2 ≠ 0 := (zero_lt_one.trans one_lt_sqrt_two).ne'
  field_simp

/-- Self-dual logarithmic radial coordinate $s_* = \log(\rho_*^{-1}) = -\log \rho_*$. -/
noncomputable def sStar : ℝ := Real.log rhoStar⁻¹
theorem sStar_def : sStar = Real.log rhoStar⁻¹ := by rfl
theorem sStar_eq_neg_log_rhoStar : sStar = -Real.log rhoStar := by rw [sStar_def, Real.log_inv]
theorem sStar_pos : 0 < sStar := by
  rw [sStar_def]; exact Real.log_pos (one_lt_inv₀ rhoStar_pos |>.mpr rhoStar_lt_one)
@[simp] theorem exp_sStar : Real.exp sStar = rhoStar⁻¹ := Real.exp_log (inv_pos.mpr rhoStar_pos)
@[simp] theorem exp_neg_sStar : Real.exp (-sStar) = rhoStar := by
  rw [Real.exp_neg, exp_sStar, inv_inv]

theorem exp_sStar_div_two : Real.exp (sStar / 2) = Real.sqrt 2 + 1 := by
  have hpos : 0 < Real.sqrt 2 + 1 := by linarith [one_lt_sqrt_two]
  have hsq : (Real.sqrt 2 + 1) ^ 2 = rhoStar⁻¹ := by
    rw [rhoStar_inv]; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
  have hlog : sStar / 2 = Real.log (Real.sqrt 2 + 1) := by
    rw [sStar_def, ← hsq, Real.log_pow]; push_cast; ring
  rw [hlog, Real.exp_log hpos]

theorem exp_neg_sStar_div_two : Real.exp (-(sStar / 2)) = Real.sqrt 2 - 1 := by
  rw [Real.exp_neg, exp_sStar_div_two]; apply inv_eq_of_mul_eq_one_right
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith

@[simp] theorem sinh_sStar_div_two : Real.sinh (sStar / 2) = 1 := by
  rw [Real.sinh_eq, exp_sStar_div_two, exp_neg_sStar_div_two]; ring
@[simp] theorem cosh_sStar_div_two : Real.cosh (sStar / 2) = Real.sqrt 2 := by
  rw [Real.cosh_eq, exp_sStar_div_two, exp_neg_sStar_div_two]; ring
@[simp] theorem sinh_sStar : Real.sinh sStar = 2 * Real.sqrt 2 := by
  rw [Real.sinh_eq, exp_sStar, exp_neg_sStar, rhoStar_inv, rhoStar_def]; ring
@[simp] theorem cosh_sStar : Real.cosh sStar = 3 := by
  rw [Real.cosh_eq, exp_sStar, exp_neg_sStar, rhoStar_inv, rhoStar_def]; ring

/-- Coherent-state ratio $\chi(\rho) = 4\rho / (1 - \rho)^2$ on $(0, 1)$. -/
noncomputable def chiOfRho (r : ℝ) : ℝ := 4 * r / (1 - r) ^ 2
theorem chiOfRho_def : chiOfRho = fun r ↦ 4 * r / (1 - r) ^ 2 := by rfl
theorem chiOfRho_apply (r : ℝ) : chiOfRho r = 4 * r / (1 - r) ^ 2 := by rfl
theorem chiOfRho_pos {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : 0 < chiOfRho r := by
  rw [chiOfRho_apply]; exact div_pos (by linarith [hr.1]) (sq_pos_of_pos (by linarith [hr.2]))
@[simp] theorem chiOfRho_rhoStar : chiOfRho rhoStar = 1 := by
  rw [chiOfRho_apply, one_sub_rhoStar, rhoStar_eq_sq]
  have hne : Real.sqrt 2 - 1 ≠ 0 := sub_ne_zero.mpr one_lt_sqrt_two.ne'
  field_simp; ring

theorem hasDerivAt_chiOfRho {r : ℝ} (hr : r ≠ 1) :
    HasDerivAt chiOfRho (4 * (1 + r) / (1 - r) ^ 3) r := by
  rw [chiOfRho_def]; have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have hd1 : HasDerivAt (fun y ↦ 4 * y) 4 r :=
    ((hasDerivAt_id' r).const_mul (4 : ℝ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun y ↦ (1 - y) ^ 2) (-2 * (1 - r)) r :=
    (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)).pow 2).congr_deriv (by dsimp; ring)
  exact (HasDerivAt.div hd1 hd2 (pow_ne_zero 2 h1)).congr_deriv (by field_simp [h1]; ring)

theorem deriv_chiOfRho {r : ℝ} (hr : r ≠ 1) :
    deriv chiOfRho r = 4 * (1 + r) / (1 - r) ^ 3 := (hasDerivAt_chiOfRho hr).deriv
theorem log_deriv_chiOfRho {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    r * deriv chiOfRho r / chiOfRho r = (1 + r) / (1 - r) := by
  rw [deriv_chiOfRho hr.2.ne, chiOfRho_apply]
  have h0 : r ≠ 0 := hr.1.ne'; have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne.symm
  field_simp [h0, h1]
theorem strictMonoOn_chiOfRho : StrictMonoOn chiOfRho (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun _ hr ↦ (hasDerivAt_chiOfRho hr.2.ne).continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [interior_Ioo] at hr; rw [deriv_chiOfRho hr.2.ne]
  exact div_pos (by linarith [hr.1]) (pow_pos (by linarith [hr.2]) 3)
theorem continuousOn_chiOfRho : ContinuousOn chiOfRho (Set.Ioo 0 1) :=
  fun _ hr ↦ (hasDerivAt_chiOfRho hr.2.ne).continuousAt.continuousWithinAt

/-- Complex extension $\chi(z) = 4z / (1 - z)^2$ along complex radial torus fibers. -/
noncomputable def chiOfRhoComplex (z : ℂ) : ℂ := 4 * z / (1 - z) ^ 2
theorem chiOfRhoComplex_def : chiOfRhoComplex = fun z : ℂ ↦ 4 * z / (1 - z) ^ 2 := by rfl
theorem chiOfRhoComplex_apply (z : ℂ) : chiOfRhoComplex z = 4 * z / (1 - z) ^ 2 := by rfl
@[simp] theorem chiOfRhoComplex_ofReal (r : ℝ) :
    chiOfRhoComplex (r : ℂ) = (chiOfRho r : ℂ) := by simp [chiOfRhoComplex_apply, chiOfRho_apply]
theorem chiOfRhoComplex_rhoStar : chiOfRhoComplex (rhoStar : ℂ) = 1 := by
  rw [chiOfRhoComplex_ofReal, chiOfRho_rhoStar, Complex.ofReal_one]

/-- Crossed-channel radial coordinate
$\hat{\rho}(\rho) = ((1 - \sqrt{\rho}) / (1 + \sqrt{\rho}))^2$. -/
noncomputable def rhoHat (r : ℝ) : ℝ := ((1 - Real.sqrt r) / (1 + Real.sqrt r)) ^ 2
theorem rhoHat_def : rhoHat = fun r ↦ ((1 - Real.sqrt r) / (1 + Real.sqrt r)) ^ 2 := by rfl
theorem rhoHat_apply (r : ℝ) : rhoHat r = ((1 - Real.sqrt r) / (1 + Real.sqrt r)) ^ 2 := by rfl
theorem rhoHat_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : rhoHat r ∈ Set.Ioo 0 1 := by
  have hu0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
  have hu1 : Real.sqrt r < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [hr.2])
  have hpos : 0 < (1 - Real.sqrt r) / (1 + Real.sqrt r) := div_pos (by linarith) (by linarith)
  have hlt : (1 - Real.sqrt r) / (1 + Real.sqrt r) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  rw [rhoHat_apply]; exact ⟨sq_pos_of_pos hpos, by nlinarith⟩
theorem sqrt_rhoHat {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    Real.sqrt (rhoHat r) = (1 - Real.sqrt r) / (1 + Real.sqrt r) := by
  have hu1 : Real.sqrt r ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hr.2
  rw [rhoHat_apply, Real.sqrt_sq (div_nonneg (by linarith) (by linarith [Real.sqrt_nonneg r]))]
theorem rhoHat_rhoHat {r : ℝ} (hr : r ∈ Set.Icc 0 1) : rhoHat (rhoHat r) = r := by
  rw [rhoHat_apply, sqrt_rhoHat hr]
  have hden : 1 + Real.sqrt r ≠ 0 := by linarith [Real.sqrt_nonneg r]
  have hsimp : (1 - (1 - Real.sqrt r) / (1 + Real.sqrt r)) /
      (1 + (1 - Real.sqrt r) / (1 + Real.sqrt r)) = Real.sqrt r := by field_simp [hden]; ring
  rw [hsimp, Real.sq_sqrt hr.1]
@[simp] theorem rhoHat_rhoStar : rhoHat rhoStar = rhoStar := by
  rw [rhoHat_apply, sqrt_rhoStar, rhoStar_eq_sq]; congr 1
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : 1 + (Real.sqrt 2 - 1) ≠ 0 := by linarith [one_lt_sqrt_two]
  field_simp [hden]; nlinarith
theorem chiOfRho_rhoHat {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    chiOfRho (rhoHat r) = (chiOfRho r)⁻¹ := by
  rw [chiOfRho_apply, chiOfRho_apply, rhoHat_apply]; set u := Real.sqrt r
  have hu0 : u ≠ 0 := (Real.sqrt_pos.mpr hr.1).ne'; have hu_sq : u ^ 2 = r := Real.sq_sqrt hr.1.le
  have h1u : 1 + u ≠ 0 := by linarith [Real.sqrt_pos.mpr hr.1]
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne.symm
  have hsub : 1 - ((1 - u) / (1 + u)) ^ 2 = 4 * u / (1 + u) ^ 2 := by field_simp [h1u]; ring
  rw [hsub]; field_simp [hu0, h1u, h1r, hr.1.ne']; rw [← hu_sq]; ring

theorem hasDerivAt_rhoHat {r : ℝ} (hr : 0 < r) :
    HasDerivAt rhoHat (-2 * (1 - Real.sqrt r) / (Real.sqrt r * (1 + Real.sqrt r) ^ 3)) r := by
  rw [rhoHat_def]; have hu_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have h1u : 1 + Real.sqrt r ≠ 0 := by linarith [Real.sqrt_pos.mpr hr]
  have hsqrt := Real.hasDerivAt_sqrt hr.ne'
  have hnum : HasDerivAt (fun y ↦ 1 - Real.sqrt y) (-(1 / (2 * Real.sqrt r))) r :=
    ((hasDerivAt_const r (1 : ℝ)).sub hsqrt).congr_deriv (by ring)
  have hden : HasDerivAt (fun y ↦ 1 + Real.sqrt y) (1 / (2 * Real.sqrt r)) r :=
    ((hasDerivAt_const r (1 : ℝ)).add hsqrt).congr_deriv (by ring)
  exact ((HasDerivAt.div hnum hden h1u).pow 2).congr_deriv
    (by dsimp; field_simp [hu_ne, h1u]; ring)
theorem deriv_rhoHat {r : ℝ} (hr : 0 < r) :
    deriv rhoHat r = -2 * (1 - Real.sqrt r) / (Real.sqrt r * (1 + Real.sqrt r) ^ 3) :=
  (hasDerivAt_rhoHat hr).deriv
theorem log_deriv_rhoHat {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    r * deriv rhoHat r / rhoHat r = -2 * Real.sqrt r / (1 - r) := by
  rw [deriv_rhoHat hr.1, rhoHat_apply]; set u := Real.sqrt r
  have hu0 : u ≠ 0 := (Real.sqrt_pos.mpr hr.1).ne'
  have hu1 : u < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [hr.2])
  have h1mu : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne.symm
  have h1pu : 1 + u ≠ 0 := by linarith [Real.sqrt_pos.mpr hr.1]
  have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne.symm
  have hu_sq : u ^ 2 = r := Real.sq_sqrt hr.1.le
  field_simp [hu0, h1mu, h1pu, h1mr]; rw [← hu_sq]; ring

/-- Cross-ratio coordinate $z(x) = e^x / (1 + e^x)$ corresponding to $x = \log(z / (1 - z))$. -/
noncomputable def zOfX (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)
theorem zOfX_def : zOfX = fun x ↦ Real.exp x / (1 + Real.exp x) := by rfl
theorem zOfX_apply (x : ℝ) : zOfX x = Real.exp x / (1 + Real.exp x) := by rfl
theorem zOfX_pos (x : ℝ) : 0 < zOfX x := div_pos (Real.exp_pos x) (by linarith [Real.exp_pos x])
theorem zOfX_lt_one (x : ℝ) : zOfX x < 1 :=
  (div_lt_one (by linarith [Real.exp_pos x])).mpr (by linarith)
theorem zOfX_mem_Ioo (x : ℝ) : zOfX x ∈ Set.Ioo 0 1 := ⟨zOfX_pos x, zOfX_lt_one x⟩
theorem one_sub_zOfX (x : ℝ) : 1 - zOfX x = 1 / (1 + Real.exp x) := by
  rw [zOfX_apply]; have hden : 1 + Real.exp x ≠ 0 := by linarith [Real.exp_pos x]
  field_simp [hden]; ring
theorem zOfX_neg (x : ℝ) : zOfX (-x) = 1 - zOfX x := by
  rw [zOfX_apply, one_sub_zOfX, Real.exp_neg]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hden : 1 + Real.exp x ≠ 0 := by linarith [Real.exp_pos x]
  have hden2 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp [he, hden, hden2]; ring
@[simp] theorem zOfX_zero : zOfX 0 = 1 / 2 := by rw [zOfX_apply, Real.exp_zero]; norm_num

/-- Radial coordinate $\rho(x) = (1 - \sqrt{1 - z(x)}) / (1 + \sqrt{1 - z(x)})$. -/
noncomputable def rhoOfX (x : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - zOfX x)) / (1 + Real.sqrt (1 - zOfX x))
theorem rhoOfX_def :
    rhoOfX = fun x ↦ (1 - Real.sqrt (1 - zOfX x)) / (1 + Real.sqrt (1 - zOfX x)) := by rfl
theorem rhoOfX_apply (x : ℝ) :
    rhoOfX x = (1 - Real.sqrt (1 - zOfX x)) / (1 + Real.sqrt (1 - zOfX x)) := by rfl
theorem rhoOfX_eq_sqrt (x : ℝ) :
    rhoOfX x = (Real.sqrt (1 + Real.exp x) - 1) / (Real.sqrt (1 + Real.exp x) + 1) := by
  rw [rhoOfX_apply, one_sub_zOfX, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hne : Real.sqrt (1 + Real.exp x) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith [Real.exp_pos x])).ne'
  have hden1 : 1 + 1 / Real.sqrt (1 + Real.exp x) ≠ 0 := by positivity
  have hden2 : Real.sqrt (1 + Real.exp x) + 1 ≠ 0 := by positivity
  field_simp [hne, hden1, hden2]
theorem rhoOfX_eq_exp_div (x : ℝ) :
    rhoOfX x = Real.exp x / (Real.sqrt (1 + Real.exp x) + 1) ^ 2 := by
  rw [rhoOfX_eq_sqrt]
  have hs_ne : Real.sqrt (1 + Real.exp x) + 1 ≠ 0 := by
    linarith [Real.sqrt_nonneg (1 + Real.exp x)]
  have hsq : Real.sqrt (1 + Real.exp x) ^ 2 = 1 + Real.exp x :=
    Real.sq_sqrt (by linarith [Real.exp_pos x])
  field_simp [hs_ne]; nlinarith
theorem log_rhoOfX_eq (x : ℝ) :
    Real.log (rhoOfX x) = x - 2 * Real.log (Real.sqrt (Real.exp x + 1) + 1) := by
  have hpos : 0 < Real.sqrt (1 + Real.exp x) + 1 := by
    linarith [Real.sqrt_nonneg (1 + Real.exp x)]
  rw [rhoOfX_eq_exp_div, Real.log_div (Real.exp_pos x).ne' (sq_pos_of_pos hpos).ne',
    Real.log_exp, Real.log_pow, add_comm (Real.exp x) 1]; push_cast; ring
theorem rhoOfX_pos (x : ℝ) : 0 < rhoOfX x := by
  rw [rhoOfX_eq_exp_div]
  exact div_pos (Real.exp_pos x) (sq_pos_of_pos (by linarith [Real.sqrt_nonneg (1 + Real.exp x)]))
theorem rhoOfX_lt_one (x : ℝ) : rhoOfX x < 1 := by
  rw [rhoOfX_eq_sqrt]
  have hgt : 1 < Real.sqrt (1 + Real.exp x) :=
    (Real.lt_sqrt zero_le_one).mpr (by linarith [Real.exp_pos x])
  exact (div_lt_one (by linarith)).mpr (by linarith)
theorem rhoOfX_mem_Ioo (x : ℝ) : rhoOfX x ∈ Set.Ioo 0 1 := ⟨rhoOfX_pos x, rhoOfX_lt_one x⟩
@[simp] theorem rhoOfX_zero : rhoOfX 0 = rhoStar := by
  rw [rhoOfX_eq_exp_div, Real.exp_zero, show (1 : ℝ) + 1 = 2 by norm_num, rhoStar_def]
  have hden : (Real.sqrt 2 + 1) ^ 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hden]; nlinarith
@[simp] theorem chiOfRho_rhoOfX (x : ℝ) : chiOfRho (rhoOfX x) = Real.exp x := by
  rw [chiOfRho_apply, rhoOfX_eq_sqrt]; set s := Real.sqrt (1 + Real.exp x)
  have hs1 : s + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (1 + Real.exp x)]
  have hsq : s ^ 2 = 1 + Real.exp x := Real.sq_sqrt (by linarith [Real.exp_pos x])
  have hsub : 1 - (s - 1) / (s + 1) = 2 / (s + 1) := by field_simp [hs1]; ring
  rw [hsub]; field_simp [hs1]; nlinarith
theorem rhoHat_rhoOfX (x : ℝ) : rhoHat (rhoOfX x) = rhoOfX (-x) := by
  apply strictMonoOn_chiOfRho.injOn (rhoHat_mem_Ioo (rhoOfX_mem_Ioo x)) (rhoOfX_mem_Ioo (-x))
  rw [chiOfRho_rhoHat (rhoOfX_mem_Ioo x), chiOfRho_rhoOfX, chiOfRho_rhoOfX, Real.exp_neg]
theorem one_add_div_one_sub_rhoOfX (x : ℝ) :
    (1 + rhoOfX x) / (1 - rhoOfX x) = Real.sqrt (1 + Real.exp x) := by
  rw [rhoOfX_eq_sqrt]
  have hs1 : Real.sqrt (1 + Real.exp x) + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (1 + Real.exp x)]
  field_simp [hs1]; ring
theorem one_sub_div_one_add_rhoOfX (x : ℝ) :
    (1 - rhoOfX x) / (1 + rhoOfX x) = (Real.sqrt (1 + Real.exp x))⁻¹ := by
  rw [← inv_div, one_add_div_one_sub_rhoOfX]
theorem one_add_div_one_sub_rhoOfX_sq (x : ℝ) :
    ((1 + rhoOfX x) / (1 - rhoOfX x)) ^ 2 = 1 + Real.exp x := by
  rw [one_add_div_one_sub_rhoOfX, Real.sq_sqrt (by linarith [Real.exp_pos x])]

theorem hasDerivAt_log_rhoOfX (x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (rhoOfX t)) ((1 - rhoOfX x) / (1 + rhoOfX x)) x := by
  rw [funext log_rhoOfX_eq, one_sub_div_one_add_rhoOfX, add_comm (1 : ℝ) (Real.exp x)]
  set s := Real.sqrt (Real.exp x + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [Real.exp_pos x])
  have hs1_pos : 0 < s + 1 := by linarith
  have hsq : s ^ 2 = Real.exp x + 1 := Real.sq_sqrt (by linarith [Real.exp_pos x])
  have hd_sqrt : HasDerivAt (fun t ↦ Real.sqrt (Real.exp t + 1)) (Real.exp x / (2 * s)) x :=
    ((Real.hasDerivAt_sqrt (by linarith [Real.exp_pos x] : Real.exp x + 1 ≠ 0)).comp x
      ((Real.hasDerivAt_exp x).add_const (1 : ℝ))).congr_deriv (by ring)
  have hd_log := (hd_sqrt.add_const (1 : ℝ)).log hs1_pos.ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'; have hs1_ne : s + 1 ≠ 0 := hs1_pos.ne'
  exact ((hasDerivAt_id' x).sub (hd_log.const_mul 2)).congr_deriv
    (by field_simp [hs_ne, hs1_ne]; nlinarith)
theorem hasDerivAt_rhoOfX (x : ℝ) :
    HasDerivAt rhoOfX (rhoOfX x * (1 - rhoOfX x) / (1 + rhoOfX x)) x := by
  have heq : rhoOfX = fun t ↦ Real.exp (Real.log (rhoOfX t)) :=
    funext fun t ↦ (Real.exp_log (rhoOfX_pos t)).symm
  have hd := (hasDerivAt_log_rhoOfX x).exp; rw [← heq] at hd
  exact hd.congr_deriv (by rw [Real.exp_log (rhoOfX_pos x)]; ring)
theorem deriv_rhoOfX (x : ℝ) :
    deriv rhoOfX x = rhoOfX x * (1 - rhoOfX x) / (1 + rhoOfX x) := (hasDerivAt_rhoOfX x).deriv
theorem log_deriv_rhoOfX (x : ℝ) :
    deriv rhoOfX x / rhoOfX x = (1 - rhoOfX x) / (1 + rhoOfX x) := by
  rw [deriv_rhoOfX]; have hne : rhoOfX x ≠ 0 := (rhoOfX_pos x).ne'; field_simp [hne]
theorem strictMono_rhoOfX : StrictMono rhoOfX :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [deriv_rhoOfX]; have h := rhoOfX_mem_Ioo x
    exact div_pos (mul_pos h.1 (by linarith [h.2])) (by linarith [h.1])
theorem continuous_rhoOfX : Continuous rhoOfX :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_rhoOfX x).continuousAt

/-- Inverse coordinate map $x(\rho) = \log \chi(\rho)$ mapping $(0, 1) \to \mathbb{R}$. -/
noncomputable def xOfRho (r : ℝ) : ℝ := Real.log (chiOfRho r)
theorem xOfRho_def : xOfRho = fun r ↦ Real.log (chiOfRho r) := by rfl
theorem xOfRho_apply (r : ℝ) : xOfRho r = Real.log (chiOfRho r) := by rfl
@[simp] theorem xOfRho_rhoOfX (x : ℝ) : xOfRho (rhoOfX x) = x := by
  rw [xOfRho_apply, chiOfRho_rhoOfX, Real.log_exp]
theorem rhoOfX_xOfRho {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : rhoOfX (xOfRho r) = r := by
  apply strictMonoOn_chiOfRho.injOn (rhoOfX_mem_Ioo _) hr
  rw [chiOfRho_rhoOfX, xOfRho_apply, Real.exp_log (chiOfRho_pos hr)]
theorem xOfRho_rhoHat {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : xOfRho (rhoHat r) = -xOfRho r := by
  rw [xOfRho_apply, xOfRho_apply, chiOfRho_rhoHat hr, Real.log_inv]
@[simp] theorem xOfRho_rhoStar : xOfRho rhoStar = 0 := by
  rw [xOfRho_apply, chiOfRho_rhoStar, Real.log_one]
theorem continuousOn_xOfRho : ContinuousOn xOfRho (Set.Ioo 0 1) :=
  ContinuousOn.log continuousOn_chiOfRho fun _ hr ↦ (chiOfRho_pos hr).ne'

/-- Shifted radial log-coordinate $s(x) = \log(\rho(x) / \rho_*)$. -/
noncomputable def sMap (x : ℝ) : ℝ := Real.log (rhoOfX x / rhoStar)
theorem sMap_def : sMap = fun x ↦ Real.log (rhoOfX x / rhoStar) := by rfl
theorem sMap_apply (x : ℝ) : sMap x = Real.log (rhoOfX x / rhoStar) := by rfl

/-- Asymptotic supremum $s_{\max} = \log(1 / \rho_*) = s_*$ of $s(x)$ as $x \to \infty$. -/
noncomputable def sMax : ℝ := Real.log (1 / rhoStar)
theorem sMax_def : sMax = Real.log (1 / rhoStar) := by rfl
theorem sMax_eq_sStar : sMax = sStar := by rw [sMax_def, sStar_def, one_div]
theorem sMax_pos : 0 < sMax := sMax_eq_sStar ▸ sStar_pos
@[simp] theorem sMap_zero : sMap 0 = 0 := by
  rw [sMap_apply, rhoOfX_zero, div_self rhoStar_ne_zero, Real.log_one]
theorem rhoOfX_eq_rhoStar_mul_exp_sMap (x : ℝ) : rhoOfX x = rhoStar * Real.exp (sMap x) := by
  rw [sMap_apply, Real.exp_log (div_pos (rhoOfX_pos x) rhoStar_pos)]; field_simp [rhoStar_ne_zero]
theorem sMap_lt_sMax (x : ℝ) : sMap x < sMax := by
  rw [sMap_apply, sMax_def]
  exact Real.log_lt_log (div_pos (rhoOfX_pos x) rhoStar_pos)
    (div_lt_div_of_pos_right (rhoOfX_lt_one x) rhoStar_pos)
theorem strictMono_sMap : StrictMono sMap := fun x _ hxy ↦ by
  rw [sMap_apply, sMap_apply]
  exact Real.log_lt_log (div_pos (rhoOfX_pos x) rhoStar_pos)
    (div_lt_div_of_pos_right (strictMono_rhoOfX hxy) rhoStar_pos)
theorem sMap_nonneg_iff {x : ℝ} : 0 ≤ sMap x ↔ 0 ≤ x := by
  nth_rw 1 [← sMap_zero]; exact strictMono_sMap.le_iff_le
theorem continuous_sMap : Continuous sMap := by
  rw [sMap_def]; exact Continuous.log (continuous_rhoOfX.div_const _)
    fun x ↦ (div_pos (rhoOfX_pos x) rhoStar_pos).ne'

/-- Inverse map $s^{-1}(u) = \log(4\sqrt{2}\sinh u + 6\cosh u - 2) - 2\log(3 - \cosh u)$. -/
noncomputable def sInv (u : ℝ) : ℝ :=
  Real.log (4 * Real.sqrt 2 * Real.sinh u + 6 * Real.cosh u - 2) - 2 * Real.log (3 - Real.cosh u)
theorem sInv_def :
    sInv = fun u ↦ Real.log (4 * Real.sqrt 2 * Real.sinh u + 6 * Real.cosh u - 2) -
      2 * Real.log (3 - Real.cosh u) := by rfl
theorem sInv_apply (u : ℝ) :
    sInv u = Real.log (4 * Real.sqrt 2 * Real.sinh u + 6 * Real.cosh u - 2) -
      2 * Real.log (3 - Real.cosh u) := by rfl
@[simp] theorem sInv_zero : sInv 0 = 0 := by
  rw [sInv_apply, Real.sinh_zero, Real.cosh_zero]
  simp only [mul_zero, mul_one, zero_add, show (6 : ℝ) - 2 = 4 by norm_num,
    show (3 : ℝ) - 1 = 2 by norm_num]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

theorem sInv_eq_xOfRho {u : ℝ} (hu : u ∈ Set.Ioo (-sMax) sMax) :
    sInv u = xOfRho (rhoStar * Real.exp u) := by
  have hu' : u ∈ Set.Ioo (-sStar) sStar := by rwa [← sMax_eq_sStar]
  set y := Real.exp u
  have hy_pos : 0 < y := Real.exp_pos u; have hy_ne : y ≠ 0 := hy_pos.ne'
  have hy_neg : Real.exp (-u) = y⁻¹ := Real.exp_neg u
  have hy_gt : rhoStar < y := exp_neg_sStar ▸ Real.exp_lt_exp.mpr hu'.1
  have hy_lt : y < rhoStar⁻¹ := exp_sStar ▸ Real.exp_lt_exp.mpr hu'.2
  have hsum : rhoStar + rhoStar⁻¹ = 6 := by rw [rhoStar_inv, rhoStar_def]; ring
  have hdiff : rhoStar⁻¹ - rhoStar = 4 * Real.sqrt 2 := by rw [rhoStar_inv, rhoStar_def]; ring
  have hnum_eq : 4 * Real.sqrt 2 * Real.sinh u + 6 * Real.cosh u - 2 =
      y⁻¹ * rhoStar⁻¹ * (y - rhoStar) ^ 2 := by
    rw [Real.sinh_eq, Real.cosh_eq, hy_neg, ← hdiff, ← hsum]
    field_simp [hy_ne, rhoStar_ne_zero]; ring
  have hden_eq : 3 - Real.cosh u = (y - rhoStar) * (rhoStar⁻¹ - y) / (2 * y) := by
    rw [Real.cosh_eq, hy_neg, show (3 : ℝ) = (rhoStar + rhoStar⁻¹) / 2 by linarith]
    field_simp [hy_ne, rhoStar_ne_zero]; ring
  have hnum_pos : 0 < 4 * Real.sqrt 2 * Real.sinh u + 6 * Real.cosh u - 2 := by
    rw [hnum_eq]; exact mul_pos (mul_pos (inv_pos.mpr hy_pos) (inv_pos.mpr rhoStar_pos))
      (sq_pos_of_pos (sub_pos.mpr hy_gt))
  have hden_pos : 0 < 3 - Real.cosh u := by
    rw [hden_eq]; exact div_pos (mul_pos (sub_pos.mpr hy_gt) (sub_pos.mpr hy_lt)) (by linarith)
  have hratio : (4 * Real.sqrt 2 * Real.sinh u + 6 * Real.cosh u - 2) / (3 - Real.cosh u) ^ 2 =
      chiOfRho (rhoStar * y) := by
    rw [hnum_eq, hden_eq, chiOfRho_apply]
    have h1 : y - rhoStar ≠ 0 := (sub_pos.mpr hy_gt).ne'
    have h2 : rhoStar⁻¹ - y ≠ 0 := (sub_pos.mpr hy_lt).ne'
    have h3 : 1 - rhoStar * y ≠ 0 := sub_ne_zero.mpr (by
      have := mul_lt_mul_of_pos_left hy_lt rhoStar_pos
      rw [mul_inv_cancel₀ rhoStar_ne_zero] at this; linarith)
    field_simp [hy_ne, rhoStar_ne_zero, h1, h2, h3]; ring
  rw [sInv_apply, xOfRho_apply, ← hratio,
    Real.log_div hnum_pos.ne' (sq_pos_of_pos hden_pos).ne', Real.log_pow]; push_cast; ring

theorem sMap_sInv {u : ℝ} (hu : u ∈ Set.Ioo (-sMax) sMax) : sMap (sInv u) = u := by
  have hmem : rhoStar * Real.exp u ∈ Set.Ioo 0 1 := ⟨mul_pos rhoStar_pos (Real.exp_pos u), by
    calc rhoStar * Real.exp u < rhoStar * Real.exp sStar :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (sMax_eq_sStar ▸ hu.2)) rhoStar_pos
      _ = 1 := by rw [exp_sStar, mul_inv_cancel₀ rhoStar_ne_zero]⟩
  rw [sInv_eq_xOfRho hu, sMap_apply, rhoOfX_xOfRho hmem,
    mul_div_cancel_left₀ _ rhoStar_ne_zero, Real.log_exp]
theorem sInv_sMap {x : ℝ} (hx : -sMax < sMap x) : sInv (sMap x) = x := by
  rw [sInv_eq_xOfRho ⟨hx, sMap_lt_sMax x⟩, ← rhoOfX_eq_rhoStar_mul_exp_sMap, xOfRho_rhoOfX]
theorem sInv_sMap_of_nonneg {x : ℝ} (hx : 0 ≤ x) : sInv (sMap x) = x :=
  sInv_sMap (lt_of_lt_of_le (neg_lt_zero.mpr sMax_pos) (sMap_nonneg_iff.mpr hx))

/-- Homeomorphism $\mathscr{C} \simeq \mathbb{R}^2$ via $\boldsymbol{\rho} \mapsto
(x(\rho_0), x(\rho_1))$. -/
noncomputable def causalDiamondHomeomorph : CausalDiamond ≃ₜ R2 where
  toFun p := vec2 (xOfRho (p.1 0)) (xOfRho (p.1 1))
  invFun x := ⟨vec2 (rhoOfX (x 0)) (rhoOfX (x 1)), ⟨rhoOfX_mem_Ioo (x 0), rhoOfX_mem_Ioo (x 1)⟩⟩
  left_inv p := by
    ext i; fin_cases i
    · exact rhoOfX_xOfRho p.2.1
    · exact rhoOfX_xOfRho p.2.2
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := Continuous.vec2_mk
    (continuousOn_xOfRho.comp_continuous
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) fun p ↦ p.2.1)
    (continuousOn_xOfRho.comp_continuous
      ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val) fun p ↦ p.2.2)
  continuous_invFun := Continuous.subtype_mk
    (Continuous.vec2_mk (continuous_rhoOfX.comp (PiLp.continuous_apply 2 _ 0))
      (continuous_rhoOfX.comp (PiLp.continuous_apply 2 _ 1))) _

@[simp] theorem causalDiamondHomeomorph_apply (p : CausalDiamond) :
    causalDiamondHomeomorph p = vec2 (xOfRho (p.1 0)) (xOfRho (p.1 1)) := by rfl
@[simp] theorem causalDiamondHomeomorph_symm_val (x : R2) :
    (causalDiamondHomeomorph.symm x : R2) = vec2 (rhoOfX (x 0)) (rhoOfX (x 1)) := by rfl

/-- The causal diamond $\mathscr{C} \cong \mathbb{R}^2$ is hemicompact, equipping
$C(\mathscr{C}, \mathbb{R})$ with a metrizable compact-open topology. -/
instance instHemicompactSpaceCausalDiamond : HemicompactSpace CausalDiamond :=
  causalDiamondHomeomorph.hemicompactSpace_iff.mpr inferInstance

/-! ### 3. Klein four-group action and classical OPE measures -/

/-- Chiral exchange $\mathcal{C}(p_0, p_1) = (p_1, p_0)$ on $\mathbb{R}^2$. -/
noncomputable def chiralSwap (p : R2) : R2 := vec2 (p 1) (p 0)
theorem chiralSwap_def : chiralSwap = fun p : R2 ↦ vec2 (p 1) (p 0) := by rfl
@[simp] theorem chiralSwap_zero_coord (p : R2) : chiralSwap p 0 = p 1 := by rfl
@[simp] theorem chiralSwap_one_coord (p : R2) : chiralSwap p 1 = p 0 := by rfl
@[simp] theorem chiralSwap_vec2 (a b : ℝ) : chiralSwap (vec2 a b) = vec2 b a := by rfl
@[simp] theorem chiralSwap_chiralSwap (p : R2) : chiralSwap (chiralSwap p) = p := vec2_eta p
@[simp] theorem chiralSwap_zero : chiralSwap 0 = 0 := vec2_zero_zero
theorem chiralSwap_neg (p : R2) : chiralSwap (-p) = -chiralSwap p := by ext i; fin_cases i <;> simp
theorem chiralSwap_smul (c : ℝ) (p : R2) : chiralSwap (c • p) = c • chiralSwap p := by
  ext i; fin_cases i <;> simp
theorem inner_chiralSwap (p q : R2) : ⟪chiralSwap p, chiralSwap q⟫_ℝ = ⟪p, q⟫_ℝ := by
  rw [r2_inner_eq, r2_inner_eq, chiralSwap_zero_coord, chiralSwap_one_coord,
    chiralSwap_zero_coord, chiralSwap_one_coord, add_comm]
theorem continuous_chiralSwap : Continuous chiralSwap :=
  Continuous.vec2_mk (PiLp.continuous_apply 2 _ 1) (PiLp.continuous_apply 2 _ 0)
theorem measurable_chiralSwap : Measurable chiralSwap := continuous_chiralSwap.measurable
theorem chiralSwap_mem_classicalSquare {p : R2} (hp : p ∈ ClassicalSquare) :
    chiralSwap p ∈ ClassicalSquare := ⟨hp.2, hp.1⟩

/-- Anti-diagonal reflection $\mathcal{R}(\eta, \bar{\eta}) = (\sqrt{2} - \bar{\eta},
\sqrt{2} - \eta)$ on $\mathbb{R}^2$. -/
noncomputable def reflR (p : R2) : R2 := vec2 (Real.sqrt 2 - p 1) (Real.sqrt 2 - p 0)
theorem reflR_def : reflR = fun p : R2 ↦ vec2 (Real.sqrt 2 - p 1) (Real.sqrt 2 - p 0) := by rfl
@[simp] theorem reflR_zero_coord (p : R2) : reflR p 0 = Real.sqrt 2 - p 1 := by rfl
@[simp] theorem reflR_one_coord (p : R2) : reflR p 1 = Real.sqrt 2 - p 0 := by rfl
@[simp] theorem reflR_vec2 (a b : ℝ) :
    reflR (vec2 a b) = vec2 (Real.sqrt 2 - b) (Real.sqrt 2 - a) := by rfl
@[simp] theorem reflR_reflR (p : R2) : reflR (reflR p) = p := by ext i; fin_cases i <;> simp
theorem continuous_reflR : Continuous reflR :=
  Continuous.vec2_mk (continuous_const.sub (PiLp.continuous_apply 2 _ 1))
    (continuous_const.sub (PiLp.continuous_apply 2 _ 0))
theorem measurable_reflR : Measurable reflR := continuous_reflR.measurable
theorem reflR_mem_classicalSquare {p : R2} (hp : p ∈ ClassicalSquare) :
    reflR p ∈ ClassicalSquare := by
  rw [mem_classicalSquare_iff] at hp ⊢
  simp only [reflR_zero_coord, reflR_one_coord, Set.mem_Icc] at hp ⊢
  exact ⟨⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩, ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩⟩

/-- Composite reflection $\mathcal{R} \circ \mathcal{C}(\eta, \bar{\eta}) =
(\sqrt{2} - \eta, \sqrt{2} - \bar{\eta})$. -/
noncomputable def reflChiral (p : R2) : R2 := vec2 (Real.sqrt 2 - p 0) (Real.sqrt 2 - p 1)
theorem reflChiral_def :
    reflChiral = fun p : R2 ↦ vec2 (Real.sqrt 2 - p 0) (Real.sqrt 2 - p 1) := by rfl
@[simp] theorem reflChiral_zero_coord (p : R2) : reflChiral p 0 = Real.sqrt 2 - p 0 := by rfl
@[simp] theorem reflChiral_one_coord (p : R2) : reflChiral p 1 = Real.sqrt 2 - p 1 := by rfl
@[simp] theorem reflChiral_vec2 (a b : ℝ) :
    reflChiral (vec2 a b) = vec2 (Real.sqrt 2 - a) (Real.sqrt 2 - b) := by rfl
@[simp] theorem reflChiral_reflChiral (p : R2) : reflChiral (reflChiral p) = p := by
  ext i; fin_cases i <;> simp
@[simp] theorem reflR_chiralSwap (p : R2) : reflR (chiralSwap p) = reflChiral p := by rfl
@[simp] theorem chiralSwap_reflR (p : R2) : chiralSwap (reflR p) = reflChiral p := by rfl
theorem continuous_reflChiral : Continuous reflChiral :=
  Continuous.vec2_mk (continuous_const.sub (PiLp.continuous_apply 2 _ 0))
    (continuous_const.sub (PiLp.continuous_apply 2 _ 1))
theorem measurable_reflChiral : Measurable reflChiral := continuous_reflChiral.measurable
theorem reflChiral_mem_classicalSquare {p : R2} (hp : p ∈ ClassicalSquare) :
    reflChiral p ∈ ClassicalSquare :=
  reflR_chiralSwap p ▸ reflR_mem_classicalSquare (chiralSwap_mem_classicalSquare hp)

/-- The discrete symmetry group $G = \langle \mathcal{R}, \mathcal{C} \rangle \cong \mathbf{V}_4$
acting on the classical spectral square $\mathcal{D} = [0, \sqrt{2}]^2$. -/
inductive KleinFour : Type
  /-- Identity element $1 \in \mathbf{V}_4$. -/
  | id : KleinFour
  /-- Chiral reflection $\mathcal{C} \in \mathbf{V}_4$. -/
  | chiral : KleinFour
  /-- Anti-diagonal reflection $\mathcal{R} \in \mathbf{V}_4$. -/
  | refl : KleinFour
  /-- Central inversion $\mathcal{R}\mathcal{C} = \mathcal{C}\mathcal{R} \in \mathbf{V}_4$. -/
  | reflChiral : KleinFour
  deriving DecidableEq, Repr

/-- Group multiplication on `KleinFour`. -/
def KleinFour.mul : KleinFour → KleinFour → KleinFour
  | .id, g | g, .id => g
  | .chiral, .chiral | .refl, .refl | .reflChiral, .reflChiral => .id
  | .chiral, .refl | .refl, .chiral => .reflChiral
  | .chiral, .reflChiral | .reflChiral, .chiral => .refl
  | .refl, .reflChiral | .reflChiral, .refl => .chiral

/-- Geometric action map of `KleinFour` on $\mathbb{R}^2$. -/
noncomputable def KleinFour.act : KleinFour → R2 → R2
  | .id => _root_.id
  | .chiral => chiralSwap
  | .refl => reflR
  | .reflChiral => Papers.arxiv_2603_28853.reflChiral

/-- Finite enumeration of `KleinFour`. -/
instance instFintypeKleinFour : Fintype KleinFour where
  elems := {.id, .chiral, .refl, .reflChiral}
  complete g := by cases g <;> simp

@[simp] theorem card_kleinFour : Fintype.card KleinFour = 4 := by rfl

/-- Commutative group structure on `KleinFour` of exponent $2$. -/
instance instCommGroupKleinFour : CommGroup KleinFour where
  mul := KleinFour.mul
  one := .id
  inv g := g
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

@[simp] theorem kleinFour_mul_self (g : KleinFour) : g * g = 1 := by cases g <;> rfl
@[simp] theorem kleinFour_sq (g : KleinFour) : g ^ 2 = 1 := by rw [sq, kleinFour_mul_self]

/-- Action of `KleinFour` on $\mathbb{R}^2$ generated by $\mathcal{C}$ and $\mathcal{R}$. -/
noncomputable instance instMulActionKleinFourR2 : MulAction KleinFour R2 where
  smul := KleinFour.act
  one_smul p := by change KleinFour.act .id p = p; rfl
  mul_smul g h p := by
    change KleinFour.act (KleinFour.mul g h) p = KleinFour.act g (KleinFour.act h p)
    cases g <;> cases h <;> ext i <;> fin_cases i <;> simp [KleinFour.mul, KleinFour.act]

@[simp] theorem kleinFour_id_smul (p : R2) : KleinFour.id • p = p := by
  change KleinFour.act .id p = p; rfl
@[simp] theorem kleinFour_chiral_smul (p : R2) : KleinFour.chiral • p = chiralSwap p := by
  change KleinFour.act .chiral p = chiralSwap p; rfl
@[simp] theorem kleinFour_refl_smul (p : R2) : KleinFour.refl • p = reflR p := by
  change KleinFour.act .refl p = reflR p; rfl
@[simp] theorem kleinFour_reflChiral_smul (p : R2) : KleinFour.reflChiral • p = reflChiral p := by
  change KleinFour.act .reflChiral p = reflChiral p; rfl

theorem kleinFour_smul_mem_classicalSquare (g : KleinFour) {p : R2} (hp : p ∈ ClassicalSquare) :
    g • p ∈ ClassicalSquare := by
  cases g <;> simp only [kleinFour_id_smul, kleinFour_chiral_smul, kleinFour_refl_smul,
    kleinFour_reflChiral_smul]
  · exact hp
  · exact chiralSwap_mem_classicalSquare hp
  · exact reflR_mem_classicalSquare hp
  · exact reflChiral_mem_classicalSquare hp

theorem continuous_kleinFour_smul (g : KleinFour) : Continuous (fun p : R2 ↦ g • p) := by
  cases g <;> simp only [kleinFour_id_smul, kleinFour_chiral_smul, kleinFour_refl_smul,
    kleinFour_reflChiral_smul]
  · exact continuous_id
  · exact continuous_chiralSwap
  · exact continuous_reflR
  · exact continuous_reflChiral

theorem measurable_kleinFour_smul (g : KleinFour) : Measurable (fun p : R2 ↦ g • p) :=
  (continuous_kleinFour_smul g).measurable

/-- A Borel probability measure $\nu$ on $\mathbb{R}^2$ is a *classical measure*
($\nu \in \mathcal{P}(\mathcal{D})^G$) if it is supported in $\mathcal{D} = [0, \sqrt{2}]^2$ and
is invariant under both $\mathcal{R}$ and $\mathcal{C}$. -/
def IsClassicalMeasure (ν : ProbabilityMeasure R2) : Prop :=
  (ν : Measure R2) ClassicalSquareᶜ = 0 ∧
    (ν : Measure R2).map reflR = (ν : Measure R2) ∧
    (ν : Measure R2).map chiralSwap = (ν : Measure R2)

theorem isClassicalMeasure_def (ν : ProbabilityMeasure R2) :
    IsClassicalMeasure ν = ((ν : Measure R2) ClassicalSquareᶜ = 0 ∧
      (ν : Measure R2).map reflR = (ν : Measure R2) ∧
      (ν : Measure R2).map chiralSwap = (ν : Measure R2)) := by rfl
@[simp, grind =] theorem isClassicalMeasure_iff {ν : ProbabilityMeasure R2} :
    IsClassicalMeasure ν ↔ (ν : Measure R2) ClassicalSquareᶜ = 0 ∧
      (ν : Measure R2).map reflR = (ν : Measure R2) ∧
      (ν : Measure R2).map chiralSwap = (ν : Measure R2) := by rfl

theorem IsClassicalMeasure.support_subset_classicalSquare {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) : (ν : Measure R2).support ⊆ ClassicalSquare :=
  measure_compl_classicalSquare_eq_zero_iff.mp hν.1
theorem IsClassicalMeasure.isCompact_support {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) : IsCompact (ν : Measure R2).support :=
  isCompact_classicalSquare.of_isClosed_subset Measure.isClosed_support
    hν.support_subset_classicalSquare
theorem IsClassicalMeasure.map_reflChiral {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) : (ν : Measure R2).map reflChiral = (ν : Measure R2) := by
  have hcomp : reflChiral = reflR ∘ chiralSwap := funext fun p ↦ (reflR_chiralSwap p).symm
  rw [hcomp, ← Measure.map_map measurable_reflR measurable_chiralSwap, hν.2.2, hν.2.1]
theorem IsClassicalMeasure.map_kleinFour {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (g : KleinFour) :
    (ν : Measure R2).map (fun p ↦ g • p) = (ν : Measure R2) := by
  cases g <;> simp only [kleinFour_id_smul, kleinFour_chiral_smul, kleinFour_refl_smul,
    kleinFour_reflChiral_smul]
  · exact Measure.map_id
  · exact hν.2.2
  · exact hν.2.1
  · exact hν.map_reflChiral

/-- Triangular fundamental domain $\mathbf{F} = \{(\eta, \bar{\eta}) \in \mathcal{D} \mid
\eta \le \bar{\eta},\; \eta + \bar{\eta} \le \sqrt{2}\}$ for the $\mathbf{V}_4$ action on
$\mathcal{D}$. -/
def FundamentalDomain : Set R2 :=
  {p ∈ ClassicalSquare | p 0 ≤ p 1 ∧ p 0 + p 1 ≤ Real.sqrt 2}
theorem fundamentalDomain_def :
    FundamentalDomain = {p ∈ ClassicalSquare | p 0 ≤ p 1 ∧ p 0 + p 1 ≤ Real.sqrt 2} := by rfl
@[simp, grind =] theorem mem_fundamentalDomain_iff {p : R2} :
    p ∈ FundamentalDomain ↔ p ∈ ClassicalSquare ∧ p 0 ≤ p 1 ∧ p 0 + p 1 ≤ Real.sqrt 2 := by rfl
theorem fundamentalDomain_subset_classicalSquare : FundamentalDomain ⊆ ClassicalSquare :=
  fun _ hp ↦ hp.1
theorem isClosed_fundamentalDomain : IsClosed FundamentalDomain :=
  isClosed_classicalSquare.inter
    ((isClosed_le (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_le ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
        continuous_const))
theorem isCompact_fundamentalDomain : IsCompact FundamentalDomain :=
  isCompact_classicalSquare.of_isClosed_subset isClosed_fundamentalDomain
    fundamentalDomain_subset_classicalSquare
theorem convex_fundamentalDomain : Convex ℝ FundamentalDomain := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_classicalSquare hp.1 hq.1 ha hb hab, by simp; nlinarith [hp.2.1, hq.2.1], ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (by nlinarith [hp.2.2, hq.2.2] :
    a * p 0 + b * q 0 + (a * p 1 + b * q 1) ≤ (a + b) * Real.sqrt 2).trans_eq (by rw [hab, one_mul])

/-- Characteristic function $\phi_\nu(\tilde{\boldsymbol{t}}) = \int
e^{i 2\pi \tilde{\boldsymbol{t}} \cdot \boldsymbol{\eta}} \, d\nu(\boldsymbol{\eta})$ of a
probability measure $\nu$ on $\mathbb{R}^2$. -/
noncomputable def charFunClassical (ν : ProbabilityMeasure R2) (t : R2) : ℂ :=
  ∫ η : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ)) ∂(ν : Measure R2)
theorem charFunClassical_def (ν : ProbabilityMeasure R2) (t : R2) :
    charFunClassical ν t =
      ∫ η : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ)) ∂(ν : Measure R2) := by rfl
theorem charFunClassical_eq_charFun (ν : ProbabilityMeasure R2) (t : R2) :
    charFunClassical ν t = MeasureTheory.charFun (ν : Measure R2) ((2 * Real.pi) • t) := by
  rw [charFunClassical_def, MeasureTheory.charFun_apply]
  congr 1 with η; rw [inner_smul_right, real_inner_comm t η]; push_cast; ring_nf
@[simp] theorem charFunClassical_zero (ν : ProbabilityMeasure R2) : charFunClassical ν 0 = 1 := by
  rw [charFunClassical_def]; simp

theorem continuous_charFunClassical (ν : ProbabilityMeasure R2) :
    Continuous (charFunClassical ν) := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine MeasureTheory.continuousAt_of_dominated ?_ ?_ (integrable_const (1 : ℝ)) ?_
  · exact Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun η : R2 ↦
      Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun η ↦ by
      have hre : (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ : ℂ)).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
  · exact Filter.Eventually.of_forall fun η ↦ (by fun_prop : Continuous fun t : R2 ↦
      Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ))).continuousAt

/-! ### 4. Crossing-symmetric unitary correlators and OPE observables -/

/-- A crossing-symmetric unitary reduced four-point correlator $\mathcal{G} \in \mathbf{G}_\Delta$
at external scaling dimension $\Delta > 0$, normalized to $1$ at the self-dual point
$\boldsymbol{\rho}_* = (3 - 2\sqrt{2}, 3 - 2\sqrt{2})$ and represented by its base OPE probability
measure $\mu(\boldsymbol{h})$ on $\mathbb{R}^2_+$ together with the unnormalized self-dual value
$\widehat{\mathcal{G}}(\boldsymbol{\rho}_*)$. -/
structure CrossingCorrelator (Δ : ℝ) where
  /-- External scaling dimension positivity $\Delta > 0$. -/
  dim_pos : 0 < Δ
  /-- Normalized base OPE probability measure $\mu(\boldsymbol{\rho}_*; \boldsymbol{h})$. -/
  baseMeasure : ProbabilityMeasure R2
  /-- Support lies in the non-negative quadrant $\mathbb{R}^2_+$. -/
  support_nonneg : (baseMeasure : Measure R2) NonnegQuadrantᶜ = 0
  /-- Unnormalized self-dual value $\widehat{\mathcal{G}}(\boldsymbol{\rho}_*)$. -/
  unnormSelfDual : ℝ
  /-- Positivity of the unnormalized self-dual value. -/
  unnormSelfDual_pos : 0 < unnormSelfDual
  /-- Unit identity operator weight $a_{\boldsymbol{0}} = 1$ yields
  $\widehat{\mathcal{G}}(\boldsymbol{\rho}_*) \mu(\{\boldsymbol{0}\}) \ge 1$. -/
  identity_lower : 1 ≤ unnormSelfDual * (baseMeasure : Measure R2).real {0}
  /-- Chiral symmetry $\boldsymbol{h} \leftrightarrow \bar{\boldsymbol{h}}$ of the base measure. -/
  chiral_symm : (baseMeasure : Measure R2).map chiralSwap = (baseMeasure : Measure R2)
  /-- Absolute convergence of the radial monomial expansion throughout $(0, 1)^2$. -/
  integrable_radial : ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1,
    Integrable (fun h : R2 ↦ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))
      (baseMeasure : Measure R2)
  /-- Direct-to-crossed ($s$-$t$) channel crossing symmetry on $(0, 1)^2$. -/
  crossing : ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1,
    (∫ h : R2, (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) ∂(baseMeasure : Measure R2)) =
      (chiOfRho r₁ * chiOfRho r₂) ^ Δ *
        (∫ h : R2, (rhoHat r₁ / rhoStar) ^ (h 0) * (rhoHat r₂ / rhoStar) ^ (h 1)
          ∂(baseMeasure : Measure R2))

namespace CrossingCorrelator

section Basic

variable {Δ : ℝ} (G : CrossingCorrelator Δ)

theorem ae_nonneg (G : CrossingCorrelator Δ) :
    ∀ᵐ h : R2 ∂(G.baseMeasure : Measure R2), 0 ≤ h 0 ∧ 0 ≤ h 1 :=
  mem_ae_iff.mpr G.support_nonneg

/-- Normalized correlator $\mathcal{G}(r_1, r_2)$ in radial coordinates $(r_1, r_2) \in
(0, 1)^2$. -/
noncomputable def evalRho (r₁ r₂ : ℝ) : ℝ :=
  ∫ h : R2, (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) ∂(G.baseMeasure : Measure R2)
theorem evalRho_def (r₁ r₂ : ℝ) : G.evalRho r₁ r₂ =
    ∫ h : R2, (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) ∂(G.baseMeasure : Measure R2) := by
  rfl
/-- Normalized correlator $\mathcal{G}(\boldsymbol{x}) = \mathcal{G}(\rho(x_0), \rho(x_1))$ in
logarithmic coherent-state coordinates $\boldsymbol{x} \in \mathbb{R}^2$. -/
noncomputable def evalX (x : R2) : ℝ := G.evalRho (rhoOfX (x 0)) (rhoOfX (x 1))
theorem evalX_def (x : R2) : G.evalX x = G.evalRho (rhoOfX (x 0)) (rhoOfX (x 1)) := by rfl
/-- Unnormalized correlator $\widehat{\mathcal{G}}(r_1, r_2) =
\widehat{\mathcal{G}}(\boldsymbol{\rho}_*) \mathcal{G}(r_1, r_2)$. -/
noncomputable def unnormEvalRho (r₁ r₂ : ℝ) : ℝ := G.unnormSelfDual * G.evalRho r₁ r₂
theorem unnormEvalRho_def (r₁ r₂ : ℝ) :
    G.unnormEvalRho r₁ r₂ = G.unnormSelfDual * G.evalRho r₁ r₂ := by rfl
/-- Unnormalized correlator $\widehat{\mathcal{G}}(\boldsymbol{x})$ on $\mathbb{R}^2$. -/
noncomputable def unnormEvalX (x : R2) : ℝ := G.unnormSelfDual * G.evalX x
theorem unnormEvalX_def (x : R2) : G.unnormEvalX x = G.unnormSelfDual * G.evalX x := by rfl

@[simp] theorem evalRho_selfDual : G.evalRho rhoStar rhoStar = 1 := by
  rw [evalRho_def, div_self rhoStar_ne_zero]; simp
@[simp] theorem evalX_zero : G.evalX 0 = 1 := by rw [evalX_def]; simp
@[simp] theorem unnormEvalRho_selfDual : G.unnormEvalRho rhoStar rhoStar = G.unnormSelfDual := by
  rw [unnormEvalRho_def, evalRho_selfDual, mul_one]

/-- Identity operator lower bound $\widehat{\mathcal{G}}(r_1, r_2) \ge 1$ on $(0, 1)^2$. -/
theorem unnormEvalRho_ge_one {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    1 ≤ G.unnormEvalRho r₁ r₂ := by
  rw [unnormEvalRho_def, evalRho_def]
  have hf_nn : ∀ h : R2, 0 ≤ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) := fun h ↦
    mul_nonneg (Real.rpow_nonneg (div_pos hr₁.1 rhoStar_pos).le _)
      (Real.rpow_nonneg (div_pos hr₂.1 rhoStar_pos).le _)
  have hset : ∫ h : R2 in ({0} : Set R2),
      (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) ∂(G.baseMeasure : Measure R2) =
      (G.baseMeasure : Measure R2).real {0} := by
    have hcongr : EqOn (fun h : R2 ↦ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))
        (fun _ ↦ (1 : ℝ)) {0} := fun h hh ↦ by rw [Set.mem_singleton_iff.mp hh]; simp
    rw [setIntegral_congr_fun (measurableSet_singleton (0 : R2)) hcongr]; simp [Measure.real]
  have hsing := hset ▸ setIntegral_le_integral (G.integrable_radial r₁ hr₁ r₂ hr₂)
    (Filter.Eventually.of_forall hf_nn)
  exact G.identity_lower.trans (mul_le_mul_of_nonneg_left hsing G.unnormSelfDual_pos.le)
theorem unnormEvalX_ge_one (x : R2) : 1 ≤ G.unnormEvalX x :=
  G.unnormEvalRho_ge_one (rhoOfX_mem_Ioo (x 0)) (rhoOfX_mem_Ioo (x 1))
theorem evalRho_pos {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    0 < G.evalRho r₁ r₂ := by
  have h := G.unnormEvalRho_ge_one hr₁ hr₂; rw [unnormEvalRho_def] at h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h) G.unnormSelfDual_pos.le
theorem evalX_pos (x : R2) : 0 < G.evalX x :=
  G.evalRho_pos (rhoOfX_mem_Ioo (x 0)) (rhoOfX_mem_Ioo (x 1))
theorem evalRho_crossing {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    G.evalRho r₁ r₂ = (chiOfRho r₁ * chiOfRho r₂) ^ Δ * G.evalRho (rhoHat r₁) (rhoHat r₂) :=
  G.crossing r₁ hr₁ r₂ hr₂
theorem evalRho_chiral (r₁ r₂ : ℝ) : G.evalRho r₂ r₁ = G.evalRho r₁ r₂ := by
  rw [evalRho_def, evalRho_def]; conv_rhs => rw [← G.chiral_symm]
  have hm : Measurable (fun h : R2 ↦ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)) :=
    (measurable_const.pow (PiLp.continuous_apply 2 _ 0).measurable).mul
      (measurable_const.pow (PiLp.continuous_apply 2 _ 1).measurable)
  rw [integral_map measurable_chiralSwap.aemeasurable hm.aestronglyMeasurable]
  congr 1 with h; simp [mul_comm]

/-- Crossing equation $\mathcal{G}(\boldsymbol{x}) = e^{\Delta (x_0 + x_1)}
\mathcal{G}(-\boldsymbol{x})$ in logarithmic coherent-state coordinates. -/
theorem evalX_crossing (x : R2) :
    G.evalX x = Real.exp (Δ * (x 0 + x 1)) * G.evalX (-x) := by
  rw [evalX_def, evalX_def, G.evalRho_crossing (rhoOfX_mem_Ioo (x 0)) (rhoOfX_mem_Ioo (x 1)),
    chiOfRho_rhoOfX, chiOfRho_rhoOfX, rhoHat_rhoOfX, rhoHat_rhoOfX, ← Real.exp_add,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm _ Δ]; rfl
theorem evalX_chiral (x : R2) : G.evalX (chiralSwap x) = G.evalX x := by
  rw [evalX_def, evalX_def, chiralSwap_zero_coord, chiralSwap_one_coord, G.evalRho_chiral]

/-- Continuity of $\mathcal{G}(r_1, r_2)$ on the causal diamond $(0, 1)^2$. -/
theorem continuousOn_evalRho :
    ContinuousOn (fun p : R2 ↦ G.evalRho (p 0) (p 1)) CausalDiamond := by
  rw [isOpen_causalDiamond.continuousOn_iff]; intro p₀ hp₀
  set b₁ := (p₀ 0 + 1) / 2; set b₂ := (p₀ 1 + 1) / 2
  have hb₁ : b₁ ∈ Set.Ioo 0 1 := ⟨by dsimp [b₁]; linarith [hp₀.1.1],
    by dsimp [b₁]; linarith [hp₀.1.2]⟩
  have hb₂ : b₂ ∈ Set.Ioo 0 1 := ⟨by dsimp [b₂]; linarith [hp₀.2.1],
    by dsimp [b₂]; linarith [hp₀.2.2]⟩
  have hU_open : IsOpen {p : R2 | p 0 ∈ Set.Ioo 0 b₁ ∧ p 1 ∈ Set.Ioo 0 b₂} :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hp₀_mem : p₀ ∈ {p : R2 | p 0 ∈ Set.Ioo 0 b₁ ∧ p 1 ∈ Set.Ioo 0 b₂} :=
    ⟨⟨hp₀.1.1, by dsimp [b₁]; linarith [hp₀.1.2]⟩, ⟨hp₀.2.1, by dsimp [b₂]; linarith [hp₀.2.2]⟩⟩
  refine MeasureTheory.continuousAt_of_dominated ?_ ?_ (G.integrable_radial b₁ hb₁ b₂ hb₂) ?_
  · exact Filter.Eventually.of_forall fun _ ↦
      ((measurable_const.pow (PiLp.continuous_apply 2 _ 0).measurable).mul
        (measurable_const.pow (PiLp.continuous_apply 2 _ 1).measurable)).aestronglyMeasurable
  · refine Filter.mem_of_superset (hU_open.mem_nhds hp₀_mem) fun p hp ↦ ?_
    filter_upwards [G.ae_nonneg] with h hh
    have h0 : 0 ≤ (p 0 / rhoStar) ^ (h 0) := Real.rpow_nonneg (div_pos hp.1.1 rhoStar_pos).le _
    have h1 : 0 ≤ (p 1 / rhoStar) ^ (h 1) := Real.rpow_nonneg (div_pos hp.2.1 rhoStar_pos).le _
    rw [Real.norm_of_nonneg (mul_nonneg h0 h1)]
    exact mul_le_mul
      (Real.rpow_le_rpow (div_pos hp.1.1 rhoStar_pos).le
        (div_le_div_of_nonneg_right hp.1.2.le rhoStar_pos.le) hh.1)
      (Real.rpow_le_rpow (div_pos hp.2.1 rhoStar_pos).le
        (div_le_div_of_nonneg_right hp.2.2.le rhoStar_pos.le) hh.2)
      h1 (Real.rpow_nonneg (div_pos hb₁.1 rhoStar_pos).le _)
  · refine Filter.Eventually.of_forall fun _ ↦ ?_
    have hc0 : ContinuousAt (fun p : R2 ↦ p 0 / rhoStar) p₀ :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).div_const rhoStar).continuousAt
    have hc1 : ContinuousAt (fun p : R2 ↦ p 1 / rhoStar) p₀ :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).div_const rhoStar).continuousAt
    exact (hc0.rpow continuousAt_const (Or.inl (div_pos hp₀.1.1 rhoStar_pos).ne')).mul
      (hc1.rpow continuousAt_const (Or.inl (div_pos hp₀.2.1 rhoStar_pos).ne'))
theorem continuous_evalX : Continuous G.evalX := by
  have heq : G.evalX = (fun p : R2 ↦ G.evalRho (p 0) (p 1)) ∘
      fun x : R2 ↦ vec2 (rhoOfX (x 0)) (rhoOfX (x 1)) := by ext x; simp [evalX_def]
  rw [heq]; exact G.continuousOn_evalRho.comp_continuous
    (Continuous.vec2_mk (continuous_rhoOfX.comp (PiLp.continuous_apply 2 _ 0))
      (continuous_rhoOfX.comp (PiLp.continuous_apply 2 _ 1)))
    fun x ↦ ⟨rhoOfX_mem_Ioo (x 0), rhoOfX_mem_Ioo (x 1)⟩

/-- Exponentially tilted normalized OPE measure $d\mu(\boldsymbol{\rho}; \boldsymbol{h})$ at base
point $(r_1, r_2) \in (0, 1)^2$. -/
noncomputable def opeMeasureAt (r₁ r₂ : ℝ) : Measure R2 :=
  ENNReal.ofReal (G.evalRho r₁ r₂)⁻¹ • (G.baseMeasure : Measure R2).withDensity
    (fun h ↦ ENNReal.ofReal ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)))
theorem opeMeasureAt_def (r₁ r₂ : ℝ) : G.opeMeasureAt r₁ r₂ =
    ENNReal.ofReal (G.evalRho r₁ r₂)⁻¹ • (G.baseMeasure : Measure R2).withDensity
      (fun h ↦ ENNReal.ofReal ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))) := by rfl
@[simp] theorem opeMeasureAt_selfDual :
    G.opeMeasureAt rhoStar rhoStar = (G.baseMeasure : Measure R2) := by
  rw [opeMeasureAt_def, evalRho_selfDual, inv_one, ENNReal.ofReal_one, one_smul,
    div_self rhoStar_ne_zero]; simp
theorem isProbabilityMeasure_opeMeasureAt {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1)
    (hr₂ : r₂ ∈ Set.Ioo 0 1) : IsProbabilityMeasure (G.opeMeasureAt r₁ r₂) := by
  constructor
  rw [opeMeasureAt_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hf_nn : ∀ h : R2, 0 ≤ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) := fun h ↦
    mul_nonneg (Real.rpow_nonneg (div_pos hr₁.1 rhoStar_pos).le _)
      (Real.rpow_nonneg (div_pos hr₂.1 rhoStar_pos).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal (G.integrable_radial r₁ hr₁ r₂ hr₂)
    (Filter.Eventually.of_forall hf_nn), ← evalRho_def,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (G.evalRho_pos hr₁ hr₂).le),
    inv_mul_cancel₀ (G.evalRho_pos hr₁ hr₂).ne', ENNReal.ofReal_one]

/-- Integrability of polynomial moments weighted by radial monomials throughout $(0, 1)^2$. -/
theorem integrable_moment_radial {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1)
    (j k : ℕ) :
    Integrable (fun h : R2 ↦ h 0 ^ j * h 1 ^ k * ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)))
      (G.baseMeasure : Measure R2) := by
  set s₁ := (r₁ + 1) / 2; set s₂ := (r₂ + 1) / 2
  have hs₁ : s₁ ∈ Set.Ioo 0 1 := ⟨by dsimp [s₁]; linarith [hr₁.1], by dsimp [s₁]; linarith [hr₁.2]⟩
  have hs₂ : s₂ ∈ Set.Ioo 0 1 := ⟨by dsimp [s₂]; linarith [hr₂.1], by dsimp [s₂]; linarith [hr₂.2]⟩
  set α₁ := Real.log (s₁ / r₁); set α₂ := Real.log (s₂ / r₂)
  have hα₁ : 0 < α₁ := Real.log_pos ((one_lt_div hr₁.1).mpr (by dsimp [s₁]; linarith [hr₁.2]))
  have hα₂ : 0 < α₂ := Real.log_pos ((one_lt_div hr₂.1).mpr (by dsimp [s₂]; linarith [hr₂.2]))
  set C₁ : ℝ := j.factorial / α₁ ^ j; set C₂ : ℝ := k.factorial / α₂ ^ k
  refine ((G.integrable_radial s₁ hs₁ s₂ hs₂).const_mul (C₁ * C₂)).mono' ?_ ?_
  · exact ((((PiLp.continuous_apply 2 _ 0).measurable.pow_const j).mul
      ((PiLp.continuous_apply 2 _ 1).measurable.pow_const k)).mul
      ((measurable_const.pow (PiLp.continuous_apply 2 _ 0).measurable).mul
        (measurable_const.pow (PiLp.continuous_apply 2 _ 1).measurable))).aestronglyMeasurable
  · filter_upwards [G.ae_nonneg] with h hh
    have hpow_le : ∀ (t r s α : ℝ) (m : ℕ), 0 ≤ t → 0 < r → 0 < s → α = Real.log (s / r) →
        0 < α → t ^ m * (r / rhoStar) ^ t ≤ (m.factorial / α ^ m) * (s / rhoStar) ^ t := by
      intro t r s α m ht hr hs hα_def hα_pos
      have hexp := Real.pow_div_factorial_le_exp (α * t) (mul_nonneg hα_pos.le ht) m
      have ht_bound : t ^ m ≤ (m.factorial / α ^ m) * Real.exp (α * t) := by
        rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr m.factorial_pos)] at hexp
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα_pos m)]; linarith
      have hexp_eq : Real.exp (α * t) * (r / rhoStar) ^ t = (s / rhoStar) ^ t := by
        rw [hα_def, ← Real.rpow_def_of_pos (div_pos hs hr),
          ← Real.mul_rpow (div_pos hs hr).le (div_pos hr rhoStar_pos).le]
        congr 1; field_simp [hr.ne', rhoStar_ne_zero]
      exact (mul_le_mul_of_nonneg_right ht_bound
        (Real.rpow_nonneg (div_pos hr rhoStar_pos).le _)).trans_eq (by rw [mul_assoc, hexp_eq])
    have hb0 := hpow_le (h 0) r₁ s₁ α₁ j hh.1 hr₁.1 hs₁.1 rfl hα₁
    have hb1 := hpow_le (h 1) r₂ s₂ α₂ k hh.2 hr₂.1 hs₂.1 rfl hα₂
    have hnn0 : 0 ≤ h 0 ^ j * (r₁ / rhoStar) ^ (h 0) :=
      mul_nonneg (pow_nonneg hh.1 j) (Real.rpow_nonneg (div_pos hr₁.1 rhoStar_pos).le _)
    have hnn1 : 0 ≤ h 1 ^ k * (r₂ / rhoStar) ^ (h 1) :=
      mul_nonneg (pow_nonneg hh.2 k) (Real.rpow_nonneg (div_pos hr₂.1 rhoStar_pos).le _)
    rw [Real.norm_of_nonneg (by nlinarith)]
    calc h 0 ^ j * h 1 ^ k * ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))
        = (h 0 ^ j * (r₁ / rhoStar) ^ (h 0)) * (h 1 ^ k * (r₂ / rhoStar) ^ (h 1)) := by ring
      _ ≤ (C₁ * (s₁ / rhoStar) ^ (h 0)) * (C₂ * (s₂ / rhoStar) ^ (h 1)) := mul_le_mul hb0 hb1 hnn1
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_pos hα₁ j).le)
            (Real.rpow_nonneg (div_pos hs₁.1 rhoStar_pos).le _))
      _ = C₁ * C₂ * ((s₁ / rhoStar) ^ (h 0) * (s₂ / rhoStar) ^ (h 1)) := by ring
theorem integrable_moment (j k : ℕ) :
    Integrable (fun h : R2 ↦ h 0 ^ j * h 1 ^ k) (G.baseMeasure : Measure R2) := by
  simpa [div_self rhoStar_ne_zero] using
    G.integrable_moment_radial rhoStar_mem_Ioo rhoStar_mem_Ioo j k

/-- Normalized OPE moments $\omega_{j, k}(r_1, r_2) = \int h_0^j h_1^k \,
d\mu(\boldsymbol{\rho}; \boldsymbol{h})$. -/
noncomputable def moment (r₁ r₂ : ℝ) (j k : ℕ) : ℝ :=
  ∫ h : R2, h 0 ^ j * h 1 ^ k ∂(G.opeMeasureAt r₁ r₂)
theorem moment_def (r₁ r₂ : ℝ) (j k : ℕ) :
    G.moment r₁ r₂ j k = ∫ h : R2, h 0 ^ j * h 1 ^ k ∂(G.opeMeasureAt r₁ r₂) := by rfl
theorem moment_eq_div {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) (j k : ℕ) :
    G.moment r₁ r₂ j k =
      (∫ h : R2, h 0 ^ j * h 1 ^ k * ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))
        ∂(G.baseMeasure : Measure R2)) / G.evalRho r₁ r₂ := by
  rw [moment_def, opeMeasureAt_def, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.mpr (G.evalRho_pos hr₁ hr₂).le)]
  have hf_meas : Measurable (fun h : R2 ↦
      ENNReal.ofReal ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))) :=
    ((measurable_const.pow (PiLp.continuous_apply 2 _ 0).measurable).mul
      (measurable_const.pow (PiLp.continuous_apply 2 _ 1).measurable)).ennreal_ofReal
  have hf_nn : ∀ h : R2, 0 ≤ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) := fun h ↦
    mul_nonneg (Real.rpow_nonneg (div_pos hr₁.1 rhoStar_pos).le _)
      (Real.rpow_nonneg (div_pos hr₂.1 rhoStar_pos).le _)
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), smul_eq_mul]
  conv_rhs => rw [div_eq_inv_mul]
  congr 1; apply integral_congr_ae; filter_upwards with h
  rw [ENNReal.toReal_ofReal (hf_nn h), smul_eq_mul, mul_comm]
@[simp] theorem moment_selfDual (j k : ℕ) :
    G.moment rhoStar rhoStar j k = ∫ h : R2, h 0 ^ j * h 1 ^ k ∂(G.baseMeasure : Measure R2) := by
  rw [moment_def, opeMeasureAt_selfDual]

/-- Pure moments $\omega_k = \omega_{k, 0}(\boldsymbol{\rho}_*)$ at the self-dual point. -/
noncomputable def pureMoment (k : ℕ) : ℝ := G.moment rhoStar rhoStar k 0
theorem pureMoment_def (k : ℕ) : G.pureMoment k = G.moment rhoStar rhoStar k 0 := by rfl
theorem pureMoment_eq (k : ℕ) :
    G.pureMoment k = ∫ h : R2, h 0 ^ k ∂(G.baseMeasure : Measure R2) := by
  rw [pureMoment_def, moment_selfDual]; simp

/-- Rescaled OPE probability measure $\nu(\boldsymbol{\eta}) = \mu(\Delta \boldsymbol{\eta})$,
pushforward of `G.baseMeasure` under $\boldsymbol{h} \mapsto \Delta^{-1} \boldsymbol{h}$. -/
noncomputable def rescaledMeasure : ProbabilityMeasure R2 :=
  G.baseMeasure.map (fun h : R2 ↦ Δ⁻¹ • h)
theorem rescaledMeasure_def : G.rescaledMeasure = G.baseMeasure.map (fun h : R2 ↦ Δ⁻¹ • h) := by
  rfl
theorem toMeasure_rescaledMeasure :
    (G.rescaledMeasure : Measure R2) = (G.baseMeasure : Measure R2).map (fun h : R2 ↦ Δ⁻¹ • h) :=
  ProbabilityMeasure.toMeasure_map G.baseMeasure
theorem rescaledMeasure_support_nonneg :
    (G.rescaledMeasure : Measure R2) NonnegQuadrantᶜ = 0 := by
  rw [toMeasure_rescaledMeasure, Measure.map_apply (continuous_const_smul Δ⁻¹).measurable
    measurableSet_nonnegQuadrant.compl]
  refine measure_mono_null ?_ G.support_nonneg
  intro h hh hmem
  exact hh ⟨mul_nonneg (inv_nonneg.mpr G.dim_pos.le) hmem.1,
    mul_nonneg (inv_nonneg.mpr G.dim_pos.le) hmem.2⟩
theorem rescaledMeasure_chiral :
    (G.rescaledMeasure : Measure R2).map chiralSwap = (G.rescaledMeasure : Measure R2) := by
  rw [toMeasure_rescaledMeasure,
    Measure.map_map measurable_chiralSwap (continuous_const_smul Δ⁻¹).measurable]
  have hcomm : chiralSwap ∘ (fun h : R2 ↦ Δ⁻¹ • h) = (fun h : R2 ↦ Δ⁻¹ • h) ∘ chiralSwap :=
    funext fun h ↦ chiralSwap_smul Δ⁻¹ h
  rw [hcomm, ← Measure.map_map (continuous_const_smul Δ⁻¹).measurable measurable_chiralSwap,
    G.chiral_symm]

/-- Characteristic function $\phi_\nu(\tilde{\boldsymbol{t}}) = \int
e^{i 2\pi \tilde{\boldsymbol{t}} \cdot \boldsymbol{\eta}} \, d\nu(\boldsymbol{\eta})$ of the
rescaled OPE measure. -/
noncomputable def charFunRescaled (t : R2) : ℂ :=
  ∫ η : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ)) ∂(G.rescaledMeasure : Measure R2)
theorem charFunRescaled_def (t : R2) : G.charFunRescaled t =
    ∫ η : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ))
      ∂(G.rescaledMeasure : Measure R2) := by rfl
theorem charFunRescaled_eq_charFunClassical (t : R2) :
    G.charFunRescaled t = charFunClassical G.rescaledMeasure t := by rfl
theorem charFunRescaled_eq_charFun (t : R2) :
    G.charFunRescaled t = MeasureTheory.charFun (G.rescaledMeasure : Measure R2)
      ((2 * Real.pi) • t) := charFunClassical_eq_charFun G.rescaledMeasure t
theorem charFunRescaled_eq_integral_baseMeasure (t : R2) :
    G.charFunRescaled t =
      ∫ h : R2, Complex.exp (Complex.I * (2 * Real.pi * ⟪t, h⟫_ℝ / Δ))
        ∂(G.baseMeasure : Measure R2) := by
  rw [charFunRescaled_def, toMeasure_rescaledMeasure]
  have hcont : Continuous (fun η : R2 ↦ Complex.exp (Complex.I * (2 * Real.pi * ⟪t, η⟫_ℝ))) := by
    fun_prop
  rw [integral_map (continuous_const_smul Δ⁻¹).measurable.aemeasurable hcont.aestronglyMeasurable]
  congr 1 with h; rw [inner_smul_right]; push_cast; ring_nf
@[simp] theorem charFunRescaled_zero : G.charFunRescaled 0 = 1 :=
  charFunClassical_zero G.rescaledMeasure
theorem continuous_charFunRescaled : Continuous G.charFunRescaled :=
  continuous_charFunClassical G.rescaledMeasure

/-- Dynamical free energy density $\lambda(\boldsymbol{x}) = \Delta^{-1} \log \mathcal{G}
(\boldsymbol{x})$ on $\mathbb{R}^2$. -/
noncomputable def dynFreeEnergy (x : R2) : ℝ := Δ⁻¹ * Real.log (G.evalX x)
theorem dynFreeEnergy_def (x : R2) : G.dynFreeEnergy x = Δ⁻¹ * Real.log (G.evalX x) := by rfl
@[simp] theorem dynFreeEnergy_zero : G.dynFreeEnergy 0 = 0 := by
  rw [dynFreeEnergy_def, evalX_zero, Real.log_one, mul_zero]
theorem dynFreeEnergy_crossing (x : R2) :
    G.dynFreeEnergy x = (x 0 + x 1) + G.dynFreeEnergy (-x) := by
  rw [dynFreeEnergy_def, dynFreeEnergy_def, G.evalX_crossing x,
    Real.log_mul (Real.exp_pos _).ne' (G.evalX_pos (-x)).ne', Real.log_exp]
  have hne : Δ ≠ 0 := G.dim_pos.ne'; field_simp [hne]
theorem dynFreeEnergy_chiral (x : R2) : G.dynFreeEnergy (chiralSwap x) = G.dynFreeEnergy x := by
  rw [dynFreeEnergy_def, dynFreeEnergy_def, G.evalX_chiral]
theorem continuous_dynFreeEnergy : Continuous G.dynFreeEnergy :=
  continuous_const.mul (G.continuous_evalX.log fun x ↦ (G.evalX_pos x).ne')

/-- Dynamical free energy density $\lambda : \mathscr{C} \to \mathbb{R}$ in radial coordinates on
the causal diamond. -/
noncomputable def dynFreeEnergyDiamond (p : CausalDiamond) : ℝ :=
  Δ⁻¹ * Real.log (G.evalRho (p.1 0) (p.1 1))
theorem dynFreeEnergyDiamond_def (p : CausalDiamond) :
    G.dynFreeEnergyDiamond p = Δ⁻¹ * Real.log (G.evalRho (p.1 0) (p.1 1)) := by rfl
theorem dynFreeEnergyDiamond_eq_comp (p : CausalDiamond) :
    G.dynFreeEnergyDiamond p = G.dynFreeEnergy (causalDiamondHomeomorph p) := by
  rw [dynFreeEnergyDiamond_def, dynFreeEnergy_def, evalX_def, causalDiamondHomeomorph_apply,
    vec2_zero, vec2_one, rhoOfX_xOfRho p.2.1, rhoOfX_xOfRho p.2.2]
theorem continuous_dynFreeEnergyDiamond : Continuous G.dynFreeEnergyDiamond := by
  rw [funext G.dynFreeEnergyDiamond_eq_comp]
  exact G.continuous_dynFreeEnergy.comp causalDiamondHomeomorph.continuous

/-- The $\alpha$-local dynamical free energy density $\lambda(\alpha; \tilde{\boldsymbol{x}}) =
\Delta^{-(1-\alpha)} \log \mathcal{G}(\Delta^{-\alpha} \tilde{\boldsymbol{x}})$. -/
noncomputable def alphaLocalFreeEnergy (α : ℝ) (x : R2) : ℝ :=
  (Δ ^ (1 - α))⁻¹ * Real.log (G.evalX ((Δ ^ α)⁻¹ • x))
theorem alphaLocalFreeEnergy_def (α : ℝ) (x : R2) :
    G.alphaLocalFreeEnergy α x = (Δ ^ (1 - α))⁻¹ * Real.log (G.evalX ((Δ ^ α)⁻¹ • x)) := by rfl
@[simp] theorem alphaLocalFreeEnergy_zero (α : ℝ) : G.alphaLocalFreeEnergy α 0 = 0 := by
  rw [alphaLocalFreeEnergy_def, smul_zero, evalX_zero, Real.log_one, mul_zero]
@[simp] theorem alphaLocalFreeEnergy_zero_alpha (x : R2) :
    G.alphaLocalFreeEnergy 0 x = G.dynFreeEnergy x := by
  rw [alphaLocalFreeEnergy_def, dynFreeEnergy_def]; simp
theorem alphaLocalFreeEnergy_eq_rescale (α : ℝ) (x : R2) :
    G.alphaLocalFreeEnergy α x = Δ ^ α * G.dynFreeEnergy ((Δ ^ α)⁻¹ • x) := by
  rw [alphaLocalFreeEnergy_def, dynFreeEnergy_def, ← mul_assoc]; congr 1
  have hpow : Δ ^ (1 - α) * Δ ^ α = Δ := by
    rw [← Real.rpow_add G.dim_pos, sub_add_cancel, Real.rpow_one]
  have h1 : Δ ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos G.dim_pos _).ne'
  have hne : Δ ≠ 0 := G.dim_pos.ne'; field_simp [h1, hne]; linarith
theorem alphaLocalFreeEnergy_crossing (α : ℝ) (x : R2) :
    G.alphaLocalFreeEnergy α x = (x 0 + x 1) + G.alphaLocalFreeEnergy α (-x) := by
  rw [G.alphaLocalFreeEnergy_eq_rescale α x, G.alphaLocalFreeEnergy_eq_rescale α (-x), smul_neg,
    G.dynFreeEnergy_crossing ((Δ ^ α)⁻¹ • x)]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hpos : Δ ^ α ≠ 0 := (Real.rpow_pos_of_pos G.dim_pos α).ne'; field_simp [hpos]
theorem alphaLocalFreeEnergy_chiral (α : ℝ) (x : R2) :
    G.alphaLocalFreeEnergy α (chiralSwap x) = G.alphaLocalFreeEnergy α x := by
  rw [alphaLocalFreeEnergy_def, alphaLocalFreeEnergy_def, ← chiralSwap_smul, G.evalX_chiral]
theorem continuous_alphaLocalFreeEnergy (α : ℝ) : Continuous (G.alphaLocalFreeEnergy α) := by
  rw [funext (G.alphaLocalFreeEnergy_eq_rescale α)]
  exact continuous_const.mul (G.continuous_dynFreeEnergy.comp (continuous_const_smul _))

end Basic

end CrossingCorrelator

/-! ### 5. Heavying sequences, regularizations, and maximally heavy observables -/

/-- A *heavying sequence* $\{(\mathcal{G}_n, \Delta_n)\}_{n \in \mathbb{N}}$ of crossing-symmetric
correlators with monotonically non-decreasing, unbounded positive external scaling dimensions. -/
structure HeavyingSequence where
  /-- Sequence of external scaling dimensions $\Delta_n > 0$. -/
  dim : ℕ → ℝ
  /-- Monotonicity $\Delta_m \le \Delta_n$ for $m \le n$. -/
  dim_mono : Monotone dim
  /-- Unboundedness $\Delta_n \to +\infty$ as $n \to \infty$. -/
  dim_tendsto : Filter.Tendsto dim Filter.atTop Filter.atTop
  /-- Sequence of crossing-symmetric normalized correlators $\mathcal{G}_n \in
  \mathbf{G}_{\Delta_n}$. -/
  corr : ∀ n, CrossingCorrelator (dim n)

theorem HeavyingSequence.dim_pos (H : HeavyingSequence) (n : ℕ) : 0 < H.dim n :=
  (H.corr n).dim_pos

/-- Order-preserving subsequences of a heavying sequence are again heavying sequences. -/
@[expose] def HeavyingSequence.subseq (H : HeavyingSequence) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    HeavyingSequence where
  dim := H.dim ∘ φ
  dim_mono := H.dim_mono.comp hφ.monotone
  dim_tendsto := H.dim_tendsto.comp hφ.tendsto_atTop
  corr n := H.corr (φ n)
@[simp] theorem HeavyingSequence.subseq_dim (H : HeavyingSequence) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) : (H.subseq φ hφ).dim = H.dim ∘ φ := by rfl
@[simp] theorem HeavyingSequence.subseq_corr (H : HeavyingSequence) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (n : ℕ) : (H.subseq φ hφ).corr n = H.corr (φ n) := by rfl

/-- A *regularization* $(\mathcal{T}, \{\Phi_n\})$ associated to a dimension sequence
$\{\Delta_n\}$ maps each correlator space $\mathbf{G}_{\Delta_n}$ into a topological target space
$\mathcal{T}$. -/
structure Regularization (Δ : ℕ → ℝ) (T : Type*) [TopologicalSpace T] where
  /-- Sequence of regularization maps $\Phi_n : \mathbf{G}_{\Delta_n} \to \mathcal{T}$. -/
  map : ∀ n, CrossingCorrelator (Δ n) → T

/-- Regulated sequence $\{\Phi_n(\mathcal{G}_n)\}_{n \in \mathbb{N}}$ in $\mathcal{T}$. -/
def Regularization.regulatedSeq {Δ : ℕ → ℝ} {T : Type*} [TopologicalSpace T]
    (R : Regularization Δ T) (G : ∀ n, CrossingCorrelator (Δ n)) : ℕ → T := fun n ↦ R.map n (G n)
@[simp] theorem Regularization.regulatedSeq_apply {Δ : ℕ → ℝ} {T : Type*} [TopologicalSpace T]
    (R : Regularization Δ T) (G : ∀ n, CrossingCorrelator (Δ n)) (n : ℕ) :
    R.regulatedSeq G n = R.map n (G n) := by rfl

/-- A regularization $(\mathcal{T}, \{\Phi_n\})$ is *good* if $\mathcal{T}$ is metrizable and for
every heavying sequence with dimension sequence $\Delta$, the regulated sequence is relatively
compact in $\mathcal{T}$. -/
def IsGoodRegularization (Δ : ℕ → ℝ) (T : Type*) [TopologicalSpace T]
    (R : Regularization Δ T) : Prop :=
  TopologicalSpace.MetrizableSpace T ∧
    (Monotone Δ → Filter.Tendsto Δ Filter.atTop Filter.atTop →
      ∀ G : ∀ n, CrossingCorrelator (Δ n), IsCompact (closure (Set.range (R.regulatedSeq G))))
theorem isGoodRegularization_def (Δ : ℕ → ℝ) (T : Type*) [TopologicalSpace T]
    (R : Regularization Δ T) : IsGoodRegularization Δ T R = (TopologicalSpace.MetrizableSpace T ∧
      (Monotone Δ → Filter.Tendsto Δ Filter.atTop Filter.atTop →
        ∀ G : ∀ n, CrossingCorrelator (Δ n),
          IsCompact (closure (Set.range (R.regulatedSeq G))))) := by rfl
@[simp, grind =] theorem isGoodRegularization_iff {Δ : ℕ → ℝ} {T : Type*} [TopologicalSpace T]
    {R : Regularization Δ T} : IsGoodRegularization Δ T R ↔ TopologicalSpace.MetrizableSpace T ∧
      (Monotone Δ → Filter.Tendsto Δ Filter.atTop Filter.atTop →
        ∀ G : ∀ n, CrossingCorrelator (Δ n),
          IsCompact (closure (Set.range (R.regulatedSeq G)))) := by rfl

/-- An element $a \in \mathcal{T}$ is a *maximally heavy observable* for a heavying sequence $H$
under regularization $R$ if $a$ is an accumulation point (`MapClusterPt`) of the regulated
sequence as $n \to \infty$. -/
def IsMaximallyHeavyObservable {T : Type*} [TopologicalSpace T] (H : HeavyingSequence)
    (R : Regularization H.dim T) (a : T) : Prop :=
  MapClusterPt a Filter.atTop (R.regulatedSeq H.corr)
theorem isMaximallyHeavyObservable_def {T : Type*} [TopologicalSpace T] (H : HeavyingSequence)
    (R : Regularization H.dim T) (a : T) :
    IsMaximallyHeavyObservable H R a = MapClusterPt a Filter.atTop (R.regulatedSeq H.corr) := by
  rfl
@[simp, grind =] theorem isMaximallyHeavyObservable_iff {T : Type*} [TopologicalSpace T]
    {H : HeavyingSequence} {R : Regularization H.dim T} {a : T} :
    IsMaximallyHeavyObservable H R a ↔ MapClusterPt a Filter.atTop (R.regulatedSeq H.corr) := by
  rfl
theorem isClosed_setOf_isMaximallyHeavyObservable {T : Type*} [TopologicalSpace T]
    (H : HeavyingSequence) (R : Regularization H.dim T) :
    IsClosed {a : T | IsMaximallyHeavyObservable H R a} := by
  have heq : {a : T | IsMaximallyHeavyObservable H R a} =
      ⋂ s ∈ Filter.map (R.regulatedSeq H.corr) Filter.atTop, closure s := by
    ext a; simp only [Set.mem_ofPred_eq, isMaximallyHeavyObservable_iff, MapClusterPt, ClusterPt,
      Filter.inf_neBot_iff, Set.mem_iInter, mem_closure_iff_nhds]
    exact ⟨fun h s hs _ hU ↦ h hU hs, fun h _ hU s hs ↦ h s hs _ hU⟩
  rw [heq]; exact isClosed_biInter fun _ _ ↦ isClosed_closure
theorem isMaximallyHeavyObservable_iff_subseq {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.MetrizableSpace T] (H : HeavyingSequence) (R : Regularization H.dim T)
    (a : T) : IsMaximallyHeavyObservable H R a ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (R.regulatedSeq H.corr ∘ φ) Filter.atTop (𝓝 a) := by
  rw [isMaximallyHeavyObservable_iff]
  exact ⟨fun h ↦ Filter.subseq_tendsto_of_neBot h,
    fun ⟨_, hφ, htend⟩ ↦ MapClusterPt.of_comp hφ.tendsto_atTop htend.mapClusterPt⟩
theorem IsGoodRegularization.exists_isMaximallyHeavyObservable {T : Type*} [TopologicalSpace T]
    (H : HeavyingSequence) {R : Regularization H.dim T} (hR : IsGoodRegularization H.dim T R) :
    ∃ a : T, IsMaximallyHeavyObservable H R a := by
  have hmem : Filter.map (R.regulatedSeq H.corr) Filter.atTop ≤
      𝓟 (closure (Set.range (R.regulatedSeq H.corr))) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun n ↦ subset_closure (Set.mem_range_self n)
  obtain ⟨a, _, ha⟩ := (hR.2 H.dim_mono H.dim_tendsto H.corr).exists_mapClusterPt hmem
  exact ⟨a, ha⟩

/-- Regularization I (on $\mathscr{C}$): dynamical free energy density in $C(\mathscr{C},
\mathbb{R})$. -/
noncomputable def dynFreeEnergyReg (Δ : ℕ → ℝ) : Regularization Δ C(CausalDiamond, ℝ) where
  map _ G := ⟨G.dynFreeEnergyDiamond, G.continuous_dynFreeEnergyDiamond⟩
@[simp] theorem dynFreeEnergyReg_map (Δ : ℕ → ℝ) (n : ℕ) (G : CrossingCorrelator (Δ n)) :
    (dynFreeEnergyReg Δ).map n G = ⟨G.dynFreeEnergyDiamond, G.continuous_dynFreeEnergyDiamond⟩ := by
  rfl
/-- Regularization I (in $\boldsymbol{x}$-coordinates): dynamical free energy density in
$C(\mathbb{R}^2, \mathbb{R})$. -/
noncomputable def dynFreeEnergyRegX (Δ : ℕ → ℝ) : Regularization Δ C(R2, ℝ) where
  map _ G := ⟨G.dynFreeEnergy, G.continuous_dynFreeEnergy⟩
@[simp] theorem dynFreeEnergyRegX_map (Δ : ℕ → ℝ) (n : ℕ) (G : CrossingCorrelator (Δ n)) :
    (dynFreeEnergyRegX Δ).map n G = ⟨G.dynFreeEnergy, G.continuous_dynFreeEnergy⟩ := by rfl
/-- Regularization II: rescaled self-dual OPE probability measure in
$\mathcal{P}(\mathbb{R}^2)$. -/
noncomputable def rescaledMeasureReg (Δ : ℕ → ℝ) : Regularization Δ (ProbabilityMeasure R2) where
  map _ G := G.rescaledMeasure
@[simp] theorem rescaledMeasureReg_map (Δ : ℕ → ℝ) (n : ℕ) (G : CrossingCorrelator (Δ n)) :
    (rescaledMeasureReg Δ).map n G = G.rescaledMeasure := by rfl
/-- Characteristic-function regularization into $C(\mathbb{R}^2, \mathbb{C})$ equipped with the
compact-open topology. -/
noncomputable def charFunRescaledReg (Δ : ℕ → ℝ) : Regularization Δ C(R2, ℂ) where
  map _ G := ⟨G.charFunRescaled, G.continuous_charFunRescaled⟩
@[simp] theorem charFunRescaledReg_map (Δ : ℕ → ℝ) (n : ℕ) (G : CrossingCorrelator (Δ n)) :
    (charFunRescaledReg Δ).map n G = ⟨G.charFunRescaled, G.continuous_charFunRescaled⟩ := by rfl
/-- Regularization III: $\alpha$-local dynamical free energy density in
$C(\mathbb{R}^2, \mathbb{R})$. -/
noncomputable def alphaLocalFreeEnergyReg (α : ℝ) (Δ : ℕ → ℝ) : Regularization Δ C(R2, ℝ) where
  map _ G := ⟨G.alphaLocalFreeEnergy α, G.continuous_alphaLocalFreeEnergy α⟩
@[simp] theorem alphaLocalFreeEnergyReg_map (α : ℝ) (Δ : ℕ → ℝ) (n : ℕ)
    (G : CrossingCorrelator (Δ n)) : (alphaLocalFreeEnergyReg α Δ).map n G =
      ⟨G.alphaLocalFreeEnergy α, G.continuous_alphaLocalFreeEnergy α⟩ := by rfl

/-! ### 6. Coherent state decomposition and coherent state rate function -/

/-- Finite-dimension pullback measure $\mu_\Delta = (\eta \mapsto \Delta \eta)_\sharp \nu$ on
$\mathbb{R}^2$. -/
noncomputable def pullbackMeasure (ν : ProbabilityMeasure R2) (Δ : ℝ) : Measure R2 :=
  (ν : Measure R2).map (fun η : R2 ↦ Δ • η)
theorem pullbackMeasure_def (ν : ProbabilityMeasure R2) (Δ : ℝ) :
    pullbackMeasure ν Δ = (ν : Measure R2).map (fun η : R2 ↦ Δ • η) := by rfl
/-- Pushforward of any probability measure under $\boldsymbol{\eta} \mapsto
\Delta \boldsymbol{\eta}$ is a probability measure. -/
instance instIsProbabilityMeasurePullbackMeasure (ν : ProbabilityMeasure R2) (Δ : ℝ) :
    IsProbabilityMeasure (pullbackMeasure ν Δ) :=
  ⟨by rw [pullbackMeasure_def, Measure.map_apply (continuous_const_smul Δ).measurable
    MeasurableSet.univ]; simp⟩

/-- Coherent-state correlator $\tilde{\mathcal{G}}_\Delta(\boldsymbol{x}) = \int
e^{\Delta \langle \boldsymbol{x}, \boldsymbol{\eta}\rangle / \sqrt{2}} \, d\nu(\boldsymbol{\eta})$
in logarithmic coordinates on $\mathbb{R}^2$. -/
noncomputable def coherentStateCorrelatorX (ν : ProbabilityMeasure R2) (Δ : ℝ) (x : R2) : ℝ :=
  ∫ η : R2, Real.exp (Δ * ⟪x, η⟫_ℝ / Real.sqrt 2) ∂(ν : Measure R2)
theorem coherentStateCorrelatorX_def (ν : ProbabilityMeasure R2) (Δ : ℝ) (x : R2) :
    coherentStateCorrelatorX ν Δ x =
      ∫ η : R2, Real.exp (Δ * ⟪x, η⟫_ℝ / Real.sqrt 2) ∂(ν : Measure R2) := by rfl
@[simp] theorem coherentStateCorrelatorX_zero (ν : ProbabilityMeasure R2) (Δ : ℝ) :
    coherentStateCorrelatorX ν Δ 0 = 1 := by rw [coherentStateCorrelatorX_def]; simp

/-- Representation of the coherent-state correlator as $\int \chi_0^{h_0/\sqrt{2}}
\chi_1^{h_1/\sqrt{2}} \, d\mu_\Delta(\boldsymbol{h})$ against the pullback measure. -/
theorem coherentStateCorrelatorX_eq_integral_pullback (ν : ProbabilityMeasure R2) (Δ : ℝ)
    (x : R2) : coherentStateCorrelatorX ν Δ x =
      ∫ h : R2, Real.exp (x 0) ^ (h 0 / Real.sqrt 2) * Real.exp (x 1) ^ (h 1 / Real.sqrt 2)
        ∂(pullbackMeasure ν Δ) := by
  rw [coherentStateCorrelatorX_def, pullbackMeasure_def]
  have hm : Measurable (fun h : R2 ↦
      Real.exp (x 0) ^ (h 0 / Real.sqrt 2) * Real.exp (x 1) ^ (h 1 / Real.sqrt 2)) :=
    (measurable_const.pow ((PiLp.continuous_apply 2 _ 0).measurable.div_const _)).mul
      (measurable_const.pow ((PiLp.continuous_apply 2 _ 1).measurable.div_const _))
  rw [integral_map (continuous_const_smul Δ).measurable.aemeasurable hm.aestronglyMeasurable]
  congr 1 with η
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    Real.log_exp, ← Real.exp_add, r2_inner_eq]
  congr 1; simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- Exact $s$-$t$ crossing symmetry of `coherentStateCorrelatorX` for any classical measure
$\nu \in \mathcal{P}(\mathcal{D})^G$. -/
theorem IsClassicalMeasure.coherentStateCorrelatorX_crossing {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (Δ : ℝ) (x : R2) :
    coherentStateCorrelatorX ν Δ x =
      Real.exp (Δ * (x 0 + x 1)) * coherentStateCorrelatorX ν Δ (-x) := by
  rw [coherentStateCorrelatorX_def, coherentStateCorrelatorX_def, ← integral_const_mul]
  conv_rhs => rw [← hν.map_reflChiral]
  have hcont : Continuous (fun η : R2 ↦
      Real.exp (Δ * (x 0 + x 1)) * Real.exp (Δ * ⟪-x, η⟫_ℝ / Real.sqrt 2)) := by fun_prop
  rw [integral_map measurable_reflChiral.aemeasurable hcont.aestronglyMeasurable]
  congr 1 with η
  rw [← Real.exp_add, r2_inner_eq, r2_inner_eq, PiLp.neg_apply, PiLp.neg_apply,
    reflChiral_zero_coord, reflChiral_one_coord]
  congr 1; have h2ne : Real.sqrt 2 ≠ 0 := (zero_lt_one.trans one_lt_sqrt_two).ne'
  field_simp [h2ne]; ring

theorem IsClassicalMeasure.coherentStateCorrelatorX_chiral {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) (Δ : ℝ) (x : R2) :
    coherentStateCorrelatorX ν Δ (chiralSwap x) = coherentStateCorrelatorX ν Δ x := by
  rw [coherentStateCorrelatorX_def, coherentStateCorrelatorX_def]; conv_rhs => rw [← hν.2.2]
  have hcont : Continuous (fun η : R2 ↦ Real.exp (Δ * ⟪x, η⟫_ℝ / Real.sqrt 2)) := by fun_prop
  rw [integral_map measurable_chiralSwap.aemeasurable hcont.aestronglyMeasurable]
  congr 1 with η; rw [← inner_chiralSwap x (chiralSwap η), chiralSwap_chiralSwap]

/-- Coherent-state correlator $\tilde{\mathcal{G}}_\Delta(\tilde{\boldsymbol{t}})$ evaluated along
the universal cover of the self-dual torus fiber $T^2_{\boldsymbol{\rho}_*}$. -/
noncomputable def coherentStateCorrelatorTorus (ν : ProbabilityMeasure R2) (Δ : ℝ) (t : R2) : ℂ :=
  ∫ η : R2,
    (chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * (2 * Real.pi * t 0 / Δ)))) ^
        ((Δ * η 0 / Real.sqrt 2 : ℝ) : ℂ) *
      (chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * (2 * Real.pi * t 1 / Δ)))) ^
        ((Δ * η 1 / Real.sqrt 2 : ℝ) : ℂ) ∂(ν : Measure R2)
theorem coherentStateCorrelatorTorus_def (ν : ProbabilityMeasure R2) (Δ : ℝ) (t : R2) :
    coherentStateCorrelatorTorus ν Δ t = ∫ η : R2,
      (chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * (2 * Real.pi * t 0 / Δ)))) ^
          ((Δ * η 0 / Real.sqrt 2 : ℝ) : ℂ) *
        (chiOfRhoComplex (rhoStar * Complex.exp (Complex.I * (2 * Real.pi * t 1 / Δ)))) ^
          ((Δ * η 1 / Real.sqrt 2 : ℝ) : ℂ) ∂(ν : Measure R2) := by rfl
@[simp] theorem coherentStateCorrelatorTorus_zero (ν : ProbabilityMeasure R2) (Δ : ℝ) :
    coherentStateCorrelatorTorus ν Δ 0 = 1 := by rw [coherentStateCorrelatorTorus_def]; simp

/-- Coherent-state rate function $\tilde{\lambda}_\nu(\boldsymbol{x}) =
\sup_{\boldsymbol{\eta} \in \mathrm{conv}(\mathrm{supp}(\nu))} \langle \boldsymbol{x},
\boldsymbol{\eta}\rangle / \sqrt{2}$. -/
noncomputable def coherentStateRateFn (ν : ProbabilityMeasure R2) (x : R2) : ℝ :=
  sSup ((fun η : R2 ↦ ⟪x, η⟫_ℝ / Real.sqrt 2) '' convexHull ℝ (ν : Measure R2).support)
theorem coherentStateRateFn_def (ν : ProbabilityMeasure R2) (x : R2) :
    coherentStateRateFn ν x =
      sSup ((fun η : R2 ↦ ⟪x, η⟫_ℝ / Real.sqrt 2) '' convexHull ℝ (ν : Measure R2).support) := by
  rfl
@[simp] theorem coherentStateRateFn_zero (ν : ProbabilityMeasure R2) :
    coherentStateRateFn ν 0 = 0 := by
  rw [coherentStateRateFn_def]
  have hne : (convexHull ℝ (ν : Measure R2).support).Nonempty :=
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero (ν : Measure R2))).convexHull
  have himg : (fun η : R2 ↦ ⟪(0 : R2), η⟫_ℝ / Real.sqrt 2) ''
      convexHull ℝ (ν : Measure R2).support = {0} := by ext y; simp [hne]
  rw [himg, csSup_singleton]

end Papers.arxiv_2603_28853
