module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.EntireSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_11902.AssocFunTheory
public import Papers.arxiv_2610_11902.ConvexNorm
public import Papers.arxiv_2610_11902.WeightEssential
public import Papers.arxiv_2610_11902.WeightSeqBasics

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Differentiation and Integration Operators on Weighted Entire Spaces (`arXiv:2610.11902`, §3.1)

Formalizes the Section 3.1 operator predicates and primitive on $H^\infty_v(\mathbb{C})$ and
$H^0_v(\mathbb{C})$, the Montel compactness criterion (`isCompactOperator_of_tail_bound`),
constructive log-convex weight criteria (`isContinuousEntireDiff_of_omega_bigO`,
`isCompactEntireDiff_of_omega_littleO`), `\label{Diffopthm}` (`diffop_seqWeight_tfae`,
`compact_diffop_seqWeight_tfae`), and Gevrey witnesses.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter MeasureTheory Metric Set Topology

/-! ### Section 1: Entire Operator Predicates, Primitive, and Weight-Equivalence Transfers -/

/-- Continuity of differentiation `f ↦ deriv f` on `WeightedEntireInfty v hv`. -/
def IsContinuousEntireDiff (v : ℝ → ℝ) (hv : IsEntireWeight v) : Prop :=
  ∃ D : WeightedEntireInfty v hv →L[ℂ] WeightedEntireInfty v hv, ∀ f z, D f z = deriv f z

/-- Compactness of differentiation `f ↦ deriv f` on `WeightedEntireInfty v hv`. -/
def IsCompactEntireDiff (v : ℝ → ℝ) (hv : IsEntireWeight v) : Prop :=
  ∃ D : WeightedEntireInfty v hv →L[ℂ] WeightedEntireInfty v hv,
    (∀ f z, D f z = deriv f z) ∧ IsCompactOperator D

/-- Continuity and surjectivity of differentiation on `WeightedEntireInfty v hv`. -/
def IsContinuousSurjectiveEntireDiff (v : ℝ → ℝ) (hv : IsEntireWeight v) : Prop :=
  ∃ D : WeightedEntireInfty v hv →L[ℂ] WeightedEntireInfty v hv,
    (∀ f z, D f z = deriv f z) ∧ Function.Surjective D

/-- Continuity of differentiation `f ↦ deriv f` on `WeightedEntireZero v hv`. -/
def IsContinuousEntireDiffZero (v : ℝ → ℝ) (hv : IsEntireWeight v) : Prop :=
  ∃ D : WeightedEntireZero v hv →L[ℂ] WeightedEntireZero v hv, ∀ f z, D f z = deriv f z

/-- Complex radial primitive `z ↦ ∫_0^z f(ζ) dζ = ∫_0^1 z * f(t z) dt`. -/
def entirePrimitive (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * f ((t : ℂ) * z)

theorem entirePrimitive_def (f : ℂ → ℂ) (z : ℂ) :
    entirePrimitive f z = ∫ t in (0 : ℝ)..1, z * f ((t : ℂ) * z) := rfl

@[simp] lemma entirePrimitive_zero (f : ℂ → ℂ) : entirePrimitive f 0 = 0 := by
  simp [entirePrimitive]

private lemma hasDerivAt_comp_real_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
    simpa [Complex.real_smul] using (hasDerivAt_id t).smul_const z
  exact ((hf ((t : ℂ) * z)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1

/-- Fundamental theorem along the radial segment: `entirePrimitive (deriv f) z = f z - f 0`. -/
theorem entirePrimitive_deriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    entirePrimitive (deriv f) z = f z - f 0 := by
  have hc : Continuous (fun t : ℝ ↦ z * deriv f ((t : ℂ) * z)) :=
    continuous_const.mul (hf.deriv.continuous.comp (Complex.continuous_ofReal.mul continuous_const))
  simpa [entirePrimitive] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_comp_real_mul hf z t) (hc.intervalIntegrable 0 1)

/-- Differentiability under the integral sign for `entirePrimitive f` of an entire function `f`. -/
theorem hasDerivAt_entirePrimitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (entirePrimitive f) (f z) z := by
  let F : ℂ → ℝ → ℂ := fun x t ↦ x * f ((t : ℂ) * x)
  let F' : ℂ → ℝ → ℂ := fun x t ↦ f ((t : ℂ) * x) + x * ((t : ℂ) * deriv f ((t : ℂ) * x))
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_closedBall (0 : ℂ) (‖z‖ + 1)).bddAbove_image hf.continuous.norm.continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_closedBall (0 : ℂ) (‖z‖ + 1)).bddAbove_image hf.deriv.continuous.norm.continuousOn
  have hcF' : ∀ x : ℂ, Continuous (F' x) := fun x ↦
    (hf.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.mul (hf.deriv.continuous.comp
        (Complex.continuous_ofReal.mul continuous_const))))
  have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := F') (x₀ := z) (bound := fun _ ↦ max M₁ 0 + (‖z‖ + 1) * (1 * max M₂ 0))
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one ‖z‖)))
    (Eventually.of_forall fun x ↦ (continuous_const.mul (hf.continuous.comp
      (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable)
    ((continuous_const.mul (hf.continuous.comp
      (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1)
    (hcF' z).aestronglyMeasurable
    (ae_of_all _ fun t ht x hx ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have htn : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
      have hxn : ‖x‖ ≤ ‖z‖ + 1 := (mem_ball_zero_iff.mp hx).le
      have htxK : (t : ℂ) * x ∈ closedBall (0 : ℂ) (‖z‖ + 1) := by
        rw [mem_closedBall_zero_iff, norm_mul]
        exact (mul_le_mul htn hxn (norm_nonneg x) zero_le_one).trans_eq (one_mul _)
      have h1 := (hM₁ ⟨_, htxK, rfl⟩).trans (le_max_left M₁ 0)
      have h2 := (hM₂ ⟨_, htxK, rfl⟩).trans (le_max_left M₂ 0)
      calc ‖F' x t‖ ≤ ‖f ((t : ℂ) * x)‖ + ‖x‖ * (‖(t : ℂ)‖ * ‖deriv f ((t : ℂ) * x)‖) :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
        _ ≤ max M₁ 0 + (‖z‖ + 1) * (1 * max M₂ 0) := by gcongr)
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun t _ x _ ↦ ((hasDerivAt_id x).mul ((hf ((t : ℂ) * x)).hasDerivAt.comp x
      (by simpa using (hasDerivAt_id x).const_mul (t : ℂ)))).congr_deriv
      (by dsimp only [F', Function.comp_apply, id_eq]; ring))).2
  have hg : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f ((s : ℂ) * z)) (F' z t) t := fun t _ ↦
    ((by simpa [Complex.real_smul] using (hasDerivAt_id t).smul_const (1 : ℂ) :
      HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t).mul
      (hasDerivAt_comp_real_mul hf z t)).congr_deriv (by dsimp only [F']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg ((hcF' z).intervalIntegrable 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero] at hftc
  change HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, F x t) (f z) z
  rwa [← hftc]

/-- If `f : ℂ → ℂ` is entire, then `entirePrimitive f` is entire. -/
theorem differentiable_entirePrimitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (entirePrimitive f) :=
  fun z ↦ (hasDerivAt_entirePrimitive hf z).differentiableAt

/-- Derivative of `entirePrimitive f` for an entire function `f`. -/
theorem deriv_entirePrimitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    deriv (entirePrimitive f) z = f z := (hasDerivAt_entirePrimitive hf z).deriv

/-- Radial integral bound for `entirePrimitive` on `WeightedEntireInfty v hv`. -/
theorem norm_entirePrimitive_le {v : ℝ → ℝ} {hv : IsEntireWeight v}
    (f : WeightedEntireInfty v hv) (z : ℂ) :
    ‖entirePrimitive f z‖ ≤ ‖f‖ * ∫ ρ in (0 : ℝ)..‖z‖, (v ρ)⁻¹ := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ ‖z * f ((t : ℂ) * z)‖) volume 0 1 :=
    ((continuous_const.mul (f.continuous.comp
      (Complex.continuous_ofReal.mul continuous_const))).norm).intervalIntegrable 0 1
  have h2 : ContinuousOn (fun t : ℝ ↦ ‖f‖ * (‖z‖ * (v (t * ‖z‖))⁻¹)) (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.inv₀
      (hv.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
        fun _ ht ↦ mul_nonneg ht.1 (norm_nonneg z))
      fun _ ht ↦ hv.ne_zero (mul_nonneg ht.1 (norm_nonneg z))))
  calc ‖entirePrimitive f z‖ ≤ ∫ t in (0 : ℝ)..1, ‖z * f ((t : ℂ) * z)‖ := by
        simpa only [entirePrimitive] using
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, ‖f‖ * (‖z‖ * (v (t * ‖z‖))⁻¹) := by
        refine intervalIntegral.integral_mono_on zero_le_one h1 (h2.intervalIntegrable_of_Icc
          zero_le_one) fun t ht ↦ ?_
        rw [norm_mul, show ‖f‖ * (‖z‖ * (v (t * ‖z‖))⁻¹) = ‖z‖ * (‖f‖ / v (t * ‖z‖)) by
          rw [div_eq_mul_inv]; ring]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
        simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] using
          f.norm_apply_le ((t : ℂ) * z)
    _ = ‖f‖ * ∫ ρ in (0 : ℝ)..‖z‖, (v ρ)⁻¹ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; congr 1
        simpa [smul_eq_mul, zero_mul, one_mul] using
          intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun ρ ↦ (v ρ)⁻¹) ‖z‖

/-- Continuity of the integration operator `entirePrimitive` on `WeightedEntireInfty v hv`. -/
def IsContinuousEntireInt (v : ℝ → ℝ) (hv : IsEntireWeight v) : Prop :=
  ∃ J : WeightedEntireInfty v hv →L[ℂ] WeightedEntireInfty v hv, ∀ f z, J f z = entirePrimitive f z

/-- Compactness of the integration operator `entirePrimitive` on `WeightedEntireInfty v hv`. -/
def IsCompactEntireInt (v : ℝ → ℝ) (hv : IsEntireWeight v) : Prop :=
  ∃ J : WeightedEntireInfty v hv →L[ℂ] WeightedEntireInfty v hv,
    (∀ f z, J f z = entirePrimitive f z) ∧ IsCompactOperator J

private def conjInfty {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁) (hv₂ : IsEntireWeight v₂)
    (heq : WeightEquiv v₁ v₂)
    (T : WeightedEntireInfty v₁ hv₁ →L[ℂ] WeightedEntireInfty v₁ hv₁) :
    WeightedEntireInfty v₂ hv₂ →L[ℂ] WeightedEntireInfty v₂ hv₂ :=
  (inclusionInfty hv₁ hv₂ heq.1).comp (T.comp (inclusionInfty hv₂ hv₁ heq.2))

private lemma conjInfty_eq_of {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁) (hv₂ : IsEntireWeight v₂)
    (heq : WeightEquiv v₁ v₂) {op : (ℂ → ℂ) → ℂ → ℂ}
    {T : WeightedEntireInfty v₁ hv₁ →L[ℂ] WeightedEntireInfty v₁ hv₁}
    (hT : ∀ f z, T f z = op f z) (f : WeightedEntireInfty v₂ hv₂) (z : ℂ) :
    conjInfty hv₁ hv₂ heq T f z = op f z := by
  have hfn : (inclusionInfty hv₂ hv₁ heq.2 f : ℂ → ℂ) = f := rfl
  simp only [conjInfty, ContinuousLinearMap.comp_apply, inclusionInfty_apply, hT, hfn]

private lemma isCompactOperator_conjInfty {v₁ v₂ : ℝ → ℝ} (hv₁ : IsEntireWeight v₁)
    (hv₂ : IsEntireWeight v₂) (heq : WeightEquiv v₁ v₂)
    {T : WeightedEntireInfty v₁ hv₁ →L[ℂ] WeightedEntireInfty v₁ hv₁}
    (hT : IsCompactOperator T) : IsCompactOperator (conjInfty hv₁ hv₂ heq T) := by
  rw [conjInfty, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (hT.comp_clm _).clm_comp _

/-- Transfer `IsContinuousEntireDiff` along weight equivalence `v₁ ∼ v₂`. -/
theorem isContinuousEntireDiff_of_weightEquiv {v₁ v₂ : ℝ → ℝ} {hv₁ : IsEntireWeight v₁}
    {hv₂ : IsEntireWeight v₂} (heq : WeightEquiv v₁ v₂) (h : IsContinuousEntireDiff v₁ hv₁) :
    IsContinuousEntireDiff v₂ hv₂ :=
  ⟨conjInfty hv₁ hv₂ heq h.choose, conjInfty_eq_of hv₁ hv₂ heq h.choose_spec⟩

/-- Transfer `IsCompactEntireDiff` along weight equivalence `v₁ ∼ v₂`. -/
theorem isCompactEntireDiff_of_weightEquiv {v₁ v₂ : ℝ → ℝ} {hv₁ : IsEntireWeight v₁}
    {hv₂ : IsEntireWeight v₂} (heq : WeightEquiv v₁ v₂) (h : IsCompactEntireDiff v₁ hv₁) :
    IsCompactEntireDiff v₂ hv₂ :=
  ⟨conjInfty hv₁ hv₂ heq h.choose, conjInfty_eq_of hv₁ hv₂ heq h.choose_spec.1,
    isCompactOperator_conjInfty hv₁ hv₂ heq h.choose_spec.2⟩

/-- Transfer `IsContinuousEntireDiffZero` along weight equivalence `v₁ ∼ v₂`. -/
theorem isContinuousEntireDiffZero_of_weightEquiv {v₁ v₂ : ℝ → ℝ} {hv₁ : IsEntireWeight v₁}
    {hv₂ : IsEntireWeight v₂} (heq : WeightEquiv v₁ v₂) (h : IsContinuousEntireDiffZero v₁ hv₁) :
    IsContinuousEntireDiffZero v₂ hv₂ := by
  obtain ⟨D, hD⟩ := h
  exact ⟨(inclusionZero hv₁ hv₂ heq.1).comp (D.comp (inclusionZero hv₂ hv₁ heq.2)), fun f z ↦ by
    have hfn : (inclusionZero hv₂ hv₁ heq.2 f : ℂ → ℂ) = f := rfl
    simp only [ContinuousLinearMap.comp_apply, inclusionZero_apply, hD, hfn]⟩

/-- Transfer `IsContinuousEntireInt` along weight equivalence `v₁ ∼ v₂`. -/
theorem isContinuousEntireInt_of_weightEquiv {v₁ v₂ : ℝ → ℝ} {hv₁ : IsEntireWeight v₁}
    {hv₂ : IsEntireWeight v₂} (heq : WeightEquiv v₁ v₂) (h : IsContinuousEntireInt v₁ hv₁) :
    IsContinuousEntireInt v₂ hv₂ :=
  ⟨conjInfty hv₁ hv₂ heq h.choose, conjInfty_eq_of hv₁ hv₂ heq h.choose_spec⟩

/-- Transfer `IsCompactEntireInt` along weight equivalence `v₁ ∼ v₂`. -/
theorem isCompactEntireInt_of_weightEquiv {v₁ v₂ : ℝ → ℝ} {hv₁ : IsEntireWeight v₁}
    {hv₂ : IsEntireWeight v₂} (heq : WeightEquiv v₁ v₂) (h : IsCompactEntireInt v₁ hv₁) :
    IsCompactEntireInt v₂ hv₂ :=
  ⟨conjInfty hv₁ hv₂ heq h.choose, conjInfty_eq_of hv₁ hv₂ heq h.choose_spec.1,
    isCompactOperator_conjInfty hv₁ hv₂ heq h.choose_spec.2⟩

/-! ### Section 2: Montel Compactness Helper -/

private lemma exists_separated_seq_of_not_totallyBounded {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hS : ¬ TotallyBounded S) :
    ∃ δ > (0 : ℝ), ∃ y : ℕ → α, (∀ n, y n ∈ S) ∧ ∀ m n, m < n → δ ≤ dist (y m) (y n) := by
  rw [Metric.totallyBounded_iff] at hS; push Not at hS; obtain ⟨δ, hδ, hnot⟩ := hS
  have hstep : ∀ L : List {x : α // x ∈ S},
      ∃ x : {x : α // x ∈ S}, ∀ y ∈ L, δ ≤ dist y.1 x.1 := fun L ↦ by
    obtain ⟨x, hxS, hfar⟩ := not_subset.mp (hnot _ (L.finite_toSet.image Subtype.val))
    exact ⟨⟨x, hxS⟩, fun y hy ↦ by_contra fun hlt ↦
      hfar (mem_iUnion₂.mpr ⟨y.1, mem_image_of_mem _ hy, mem_ball_comm.mpr (not_le.mp hlt)⟩)⟩
  let step := fun L ↦ Classical.choose (hstep L)
  let lists : ℕ → List {x : α // x ∈ S} := Nat.rec [] fun _ L ↦ step L :: L
  have hmem : ∀ {m n : ℕ}, m < n → step (lists m) ∈ lists n := fun {m n} hmn ↦ by
    induction n with | zero => omega | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hk | rfl
      · exact List.mem_cons_of_mem _ (ih hk)
      · exact List.mem_cons_self
  exact ⟨δ, hδ, fun n ↦ (step (lists n)).1, fun n ↦ (step (lists n)).2,
    fun _ _ hmn ↦ (Classical.choose_spec (hstep _)) _ (hmem hmn)⟩

/-- Montel compactness criterion on `WeightedEntireInfty v hv`: a continuous linear operator whose
unit ball satisfies uniform weighted tail decay at infinity is compact. -/
theorem isCompactOperator_of_tail_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {v : ℝ → ℝ} {hv : IsEntireWeight v} (T : E →L[ℂ] WeightedEntireInfty v hv)
    (htail : ∀ ε > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ f : E, ‖f‖ ≤ 1 →
      ∀ z : ℂ, R ≤ ‖z‖ → ‖T f z‖ * v ‖z‖ ≤ ε) : IsCompactOperator T := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall T.toLinearMap zero_lt_one).mpr ?_
  by_contra hntb
  obtain ⟨δ, hδ, y, hyS, hsep⟩ := exists_separated_seq_of_not_totallyBounded hntb
  let f : ℕ → E := fun n ↦ Classical.choose (hyS n)
  have hf_norm : ∀ n, ‖f n‖ ≤ 1 := fun n ↦
    mem_closedBall_zero_iff.mp (Classical.choose_spec (hyS n)).1
  have hf_eq : ∀ n, T (f n) = y n := fun n ↦ (Classical.choose_spec (hyS n)).2
  let F : ℕ → ℂ → ℂ := fun n z ↦ T (f n) z
  have hlocbdd : TauCeti.IsLocallyBoundedOn F Set.univ := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K _ hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    exact ⟨‖T‖ / v (max R₀ 0), fun n z hz ↦ ((T (f n)).norm_apply_le z).trans (div_le_div₀
      (norm_nonneg T) ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg T) (hf_norm n)))
      (hv.pos (le_max_right R₀ 0)) (hv.antitoneOn (norm_nonneg z) (le_max_right R₀ 0)
        ((mem_closedBall_zero_iff.mp (hR₀ hz)).trans (le_max_left R₀ 0))))⟩
  obtain ⟨φ, g, hφ, _, hconv⟩ :=
    TauCeti.montel isOpen_univ (fun n ↦ (T (f n)).differentiable.differentiableOn) hlocbdd
  obtain ⟨R, _, hR_bd⟩ := htail (δ / 4) (by positivity)
  have hv0 : 0 < v 0 := hv.pos le_rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hconv
      (closedBall (0 : ℂ) R) (subset_univ _) (isCompact_closedBall (0 : ℂ) R))
    (δ / (4 * v 0)) (by positivity))
  have hdiff_le : ‖T (f (φ N)) - T (f (φ (N + 1)))‖ ≤ δ / 2 := by
    refine (T (f (φ N)) - T (f (φ (N + 1)))).norm_le_of_forall_mul_le fun z ↦ ?_
    rw [WeightedEntireInfty.sub_apply]
    rcases le_or_gt ‖z‖ R with hzR | hzR
    · have hzB : z ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hzR
      have htri : ‖F (φ N) z - F (φ (N + 1)) z‖ ≤ δ / (2 * v 0) := by
        have hsum := norm_add_le (F (φ N) z - g z) (g z - F (φ (N + 1)) z)
        rw [sub_add_sub_cancel, norm_sub_rev (F (φ N) z) (g z)] at hsum
        simp_rw [← dist_eq_norm] at hsum ⊢
        have hadd : δ / (4 * v 0) + δ / (4 * v 0) = δ / (2 * v 0) := by
          rw [← add_div, ← two_mul, show (4 : ℝ) * v 0 = 2 * (2 * v 0) by ring,
            mul_div_mul_left _ _ two_ne_zero]
        exact hsum.trans ((add_lt_add (hN N le_rfl z hzB) (hN (N + 1) (Nat.le_succ N) z
          hzB)).le.trans_eq hadd)
      exact (mul_le_mul htri (hv.le_zero (norm_nonneg z)) (hv.nonneg (norm_nonneg z))
        (by positivity)).trans_eq (by field_simp [hv0.ne'])
    · exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (hv.nonneg (norm_nonneg z))).trans <|
        (add_mul _ _ _).le.trans ((add_le_add (hR_bd _ (hf_norm _) z hzR.le)
          (hR_bd _ (hf_norm _) z hzR.le)).trans_eq (by ring))
  have hsep_N := hsep (φ N) (φ (N + 1)) (hφ (Nat.lt_succ_self N))
  rw [← hf_eq (φ N), ← hf_eq (φ (N + 1)), dist_eq_norm] at hsep_N; linarith

/-! ### Section 3: Log-Convex Weight Criteria for Continuity and Compactness of $D$ -/

private lemma omega_add_sub_le_of_logConvex {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    (hvn : IsNormalizedEntireWeight v) {r R : ℝ} (hr : 1 ≤ r) (hR : 1 ≤ R) :
    omegaOfWeight v (r + R) - omegaOfWeight v r ≤
      (R / (r * Real.log 2)) * omegaOfWeight v (2 * (r + R)) := by
  have hr_pos : 0 < r := by linarith
  have hrR_pos : 0 < r + R := by linarith
  have hr2_pos : 0 < 2 * (r + R) := by linarith
  set x := Real.log r; set y := Real.log (r + R); set z := Real.log (2 * (r + R))
  have hxy : x < y := Real.log_lt_log hr_pos (by linarith)
  have hyz : y < z := Real.log_lt_log hrR_pos (by linarith)
  have hsec := (div_le_iff₀' (sub_pos.mpr hxy)).mp
    (hv.convexOn_phi.secant_mono_aux2 (mem_univ x) (mem_univ z) hxy hyz)
  have hphi : ∀ {u : ℝ}, 0 < u → phiOfWeight v (Real.log u) = omegaOfWeight v u :=
    fun hu ↦ by simp only [phiOfWeight_apply, omegaOfWeight_apply, Real.exp_log hu]
  have hyx_le : y - x ≤ R / r := by
    rw [show y - x = Real.log ((r + R) / r) from (Real.log_div hrR_pos.ne' hr_pos.ne').symm]
    exact (Real.log_le_sub_one_of_pos (div_pos hrR_pos hr_pos)).trans_eq
      (by field_simp [hr_pos.ne']; ring)
  have hzx_ge : Real.log 2 ≤ z - x := by
    rw [show z - x = Real.log (2 * (r + R) / r) from (Real.log_div hr2_pos.ne' hr_pos.ne').symm]
    exact Real.log_le_log zero_lt_two ((le_div_iff₀ hr_pos).mpr (by linarith))
  have hphix_nn : 0 ≤ phiOfWeight v x := by
    rw [hphi hr_pos, omegaOfWeight_apply, neg_nonneg]
    exact Real.log_nonpos (hv.isEntireWeight.nonneg hr_pos.le)
      ((hv.isEntireWeight.antitoneOn zero_le_one hr_pos.le hr).trans
        (hvn.eq_one ⟨zero_le_one, le_rfl⟩).le)
  have hphiz_nn : 0 ≤ phiOfWeight v z - phiOfWeight v x :=
    sub_nonneg.mpr (monotone_phiOfWeight hv.isEntireWeight (hxy.trans hyz).le)
  have hquot_le := div_le_div₀ (by rw [← hphi hr2_pos]; linarith)
    (by rw [hphi hr2_pos]; linarith : phiOfWeight v z - phiOfWeight v x ≤
      omegaOfWeight v (2 * (r + R))) (Real.log_pos one_lt_two) hzx_ge
  calc omegaOfWeight v (r + R) - omegaOfWeight v r
      = phiOfWeight v y - phiOfWeight v x := by rw [hphi hr_pos, hphi hrR_pos]
    _ ≤ (y - x) * ((phiOfWeight v z - phiOfWeight v x) / (z - x)) := hsec
    _ ≤ (R / r) * (omegaOfWeight v (2 * (r + R)) / Real.log 2) := mul_le_mul hyx_le hquot_le
        (div_nonneg hphiz_nn (sub_pos.mpr (hxy.trans hyz)).le) (div_nonneg (by linarith) hr_pos.le)
    _ = (R / (r * Real.log 2)) * omegaOfWeight v (2 * (r + R)) := by ring

private lemma entireDiff_of_step_ratio {v : ℝ → ℝ} (hv : IsEntireWeight v) {M : ℝ} (hM : 1 ≤ M)
    (hstep : ∀ r ≥ (0 : ℝ), v r ≤ M * v (r + 1)) :
    IsContinuousEntireDiff v hv ∧ IsContinuousEntireDiffZero v hv := by
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hcauchy : ∀ (f : WeightedEntireInfty v hv) (z : ℂ) (K : ℝ), 0 ≤ K →
      (∀ w ∈ sphere z 1, ‖f w‖ * v ‖w‖ ≤ K) → ‖deriv f z‖ * v ‖z‖ ≤ M * K := fun f z K hK hbd ↦ by
    have hvz1 : 0 < v (‖z‖ + 1) := hv.pos (add_nonneg (norm_nonneg z) zero_le_one)
    have hderiv_le : ‖deriv f z‖ ≤ K / v (‖z‖ + 1) := by
      simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        zero_lt_one f.differentiable.diffContOnCl fun w hw ↦ by
          have hwn : ‖w‖ ≤ ‖z‖ + 1 := by
            have := norm_add_le (w - z) z
            rwa [sub_add_cancel, mem_sphere_iff_norm.mp hw, add_comm] at this
          exact ((le_div_iff₀ (hv.pos (norm_nonneg w))).mpr (hbd w hw)).trans
            (div_le_div_of_nonneg_left hK hvz1
              (hv.antitoneOn (norm_nonneg w) (add_nonneg (norm_nonneg z) zero_le_one) hwn))
    exact (mul_le_mul hderiv_le (hstep ‖z‖ (norm_nonneg z)) (hv.nonneg (norm_nonneg z))
      (div_nonneg hK hvz1.le)).trans_eq (by field_simp [hvz1.ne'])
  let D : WeightedEntireInfty v hv →L[ℂ] WeightedEntireInfty v hv := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨deriv f, f.differentiable.deriv, ⟨M * ‖f‖, by
        rintro _ ⟨z, rfl⟩
        exact hcauchy f z ‖f‖ (norm_nonneg f) fun w _ ↦ f.norm_apply_mul_le w⟩⟩
      map_add' := fun f g ↦ WeightedEntireInfty.ext fun _ ↦
        deriv_add f.differentiable.differentiableAt g.differentiable.differentiableAt
      map_smul' := fun c f ↦ WeightedEntireInfty.ext fun _ ↦
        deriv_const_mul c f.differentiable.differentiableAt }
    M fun f ↦ WeightedEntireInfty.norm_le_of_forall_mul_le _ fun z ↦
      hcauchy f z ‖f‖ (norm_nonneg f) fun w _ ↦ f.norm_apply_mul_le w
  let D₀ : WeightedEntireZero v hv →L[ℂ] WeightedEntireZero v hv := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨D f.toInfty, by
        rw [Metric.tendsto_nhds]; intro ε hε
        have hfar : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, ‖f w‖ * v ‖w‖ < ε / (2 * M) := by
          rw [Metric.cobounded_eq_cocompact]
          refine (Metric.tendsto_nhds.mp f.tendsto_zero (ε / (2 * M)) (by positivity)).mono
            fun w hw ↦ ?_
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _)
            (hv.nonneg (norm_nonneg w)))] at hw
        obtain ⟨R₀, _, hR₀⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hfar
        rw [← Metric.cobounded_eq_cocompact,
          (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff]
        refine ⟨max R₀ 0 + 1, trivial, fun z hz ↦ ?_⟩
        have hz' : max R₀ 0 + 1 ≤ ‖z‖ := hz
        have hbd_z := hcauchy f.toInfty z (ε / (2 * M)) (by positivity) fun w hw ↦ (hR₀ (by
          have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa using norm_add_le w (z - w)
          have hzw : ‖z - w‖ = 1 := by rw [norm_sub_rev, mem_sphere_iff_norm.mp hw]
          change R₀ ≤ ‖w‖; linarith [le_max_left R₀ 0])).le
        rw [show M * (ε / (2 * M)) = ε / 2 by field_simp [hMpos.ne']] at hbd_z
        rw [show (D f.toInfty) z = deriv f z from rfl, Real.dist_eq, sub_zero, abs_of_nonneg
          (mul_nonneg (norm_nonneg _) (hv.nonneg (norm_nonneg z)))]
        exact hbd_z.trans_lt (half_lt_self hε)⟩
      map_add' := fun f g ↦ WeightedEntireZero.ext fun _ ↦
        deriv_add f.differentiable.differentiableAt g.differentiable.differentiableAt
      map_smul' := fun c f ↦ WeightedEntireZero.ext fun _ ↦
        deriv_const_mul c f.differentiable.differentiableAt }
    M fun f ↦ WeightedEntireInfty.norm_le_of_forall_mul_le _ fun z ↦
      hcauchy f.toInfty z ‖f‖ (norm_nonneg f) fun w _ ↦ f.norm_apply_mul_le w
  exact ⟨⟨D, fun _ _ ↦ rfl⟩, ⟨D₀, fun _ _ ↦ rfl⟩⟩

private lemma omega_bigO_of_littleO {v : ℝ → ℝ} (hv : IsEntireWeight v)
    (ho : Tendsto (fun t ↦ omegaOfWeight v t / t) atTop (𝓝 0)) :
    ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight v t ≤ C * t + C := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (ho.eventually (Iic_mem_nhds zero_lt_one))
  refine ⟨max 1 (omegaOfWeight v (max R₀ 1)), le_max_left _ _, fun t ht ↦ ?_⟩
  rcases le_or_gt t (max R₀ 1) with htR | htR
  · have hle := monotoneOn_omegaOfWeight hv ht (zero_le_one.trans (le_max_right R₀ 1)) htR
    have hC_ge := le_max_right (1 : ℝ) (omegaOfWeight v (max R₀ 1))
    linarith [mul_nonneg (zero_le_one.trans (le_max_left 1 (omegaOfWeight v (max R₀ 1)))) ht]
  · have hle_t := (div_le_one (lt_of_lt_of_le (zero_lt_one.trans_le (le_max_right R₀ 1))
      htR.le)).mp (hR₀ t ((le_max_left R₀ 1).trans htR.le))
    nlinarith [le_max_left (1 : ℝ) (omegaOfWeight v (max R₀ 1))]

/-- Continuity of differentiation on both $H^\infty_v(\mathbb{C})$ and $H^0_v(\mathbb{C})$ for a
log-convex weight `v` satisfying `-\log v(t) = O(t)`. -/
theorem isContinuousEntireDiff_of_omega_bigO {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    (hO : ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight v t ≤ C * t + C) :
    IsContinuousEntireDiff v hv.isEntireWeight ∧
      IsContinuousEntireDiffZero v hv.isEntireWeight := by
  obtain ⟨hvn_norm, hvn_lc, ⟨r₀, hr₀, heq⟩, hequiv⟩ := normalizeLogConvexEntireWeight_spec v hv
  let vn := normalizeLogConvexEntireWeight v hv
  obtain ⟨C, hC, hCO⟩ := hO; let C₁ : ℝ := max C (C * r₀ + C)
  have hC₁ : 1 ≤ C₁ := hC.trans (le_max_left _ _)
  have hvn_bigO : ∀ t ≥ (0 : ℝ), omegaOfWeight vn t ≤ C₁ * t + C₁ := fun t ht ↦ by
    rcases le_or_gt r₀ t with htr | htr
    · have heqt : omegaOfWeight vn t = omegaOfWeight v t := by
        dsimp only [vn]; rw [omegaOfWeight_apply, omegaOfWeight_apply, heq t htr]
      rw [heqt]; exact (hCO t ht).trans (by gcongr <;> exact le_max_left _ _)
    · have hmono := monotoneOn_omegaOfWeight hvn_lc.isEntireWeight ht (zero_le_one.trans hr₀) htr.le
      have heqr : omegaOfWeight vn r₀ = omegaOfWeight v r₀ := by
        dsimp only [vn]; rw [omegaOfWeight_apply, omegaOfWeight_apply, heq r₀ le_rfl]
      have hbd := (hCO r₀ (zero_le_one.trans hr₀)).trans (le_max_right C (C * r₀ + C))
      linarith [mul_nonneg (zero_le_one.trans hC₁) ht]
  let M : ℝ := max (Real.exp (5 * C₁ / Real.log 2)) (vn 2)⁻¹
  have hvn2_pos : 0 < vn 2 := hvn_lc.isEntireWeight.pos (by norm_num)
  have hvn2_le1 : vn 2 ≤ 1 := by
    simpa [hvn_norm.eq_one ⟨zero_le_one, le_rfl⟩] using
      hvn_lc.isEntireWeight.antitoneOn zero_le_one (by norm_num) (by norm_num : (1 : ℝ) ≤ 2)
  have hM : 1 ≤ M := ((one_le_inv₀ hvn2_pos).mpr hvn2_le1).trans (le_max_right _ _)
  have hstep : ∀ r ≥ (0 : ℝ), vn r ≤ M * vn (r + 1) := fun r hr ↦ by
    rcases lt_or_ge r 1 with hr1 | hr1
    · have hvnr : vn r = 1 := by dsimp only [vn]; rw [hvn_norm.eq_one ⟨hr, hr1.le⟩]
      have hvn_r1 := hvn_lc.isEntireWeight.antitoneOn (add_nonneg hr zero_le_one) zero_le_two
        (by linarith)
      exact (hvnr.trans (inv_mul_cancel₀ hvn2_pos.ne').symm).trans_le
        (mul_le_mul (le_max_right _ _) hvn_r1 hvn2_pos.le (zero_le_one.trans hM))
    · have hconv := omega_add_sub_le_of_logConvex hvn_lc hvn_norm hr1 le_rfl
      have h2r : omegaOfWeight vn (2 * (r + 1)) ≤ 5 * C₁ * r := by
        have h1 := hvn_bigO (2 * (r + 1)) (by linarith); nlinarith [zero_le_one.trans hC₁]
      have hsub_le : omegaOfWeight vn (r + 1) - omegaOfWeight vn r ≤ 5 * C₁ / Real.log 2 :=
        hconv.trans ((mul_le_mul_of_nonneg_left h2r (by positivity)).trans_eq (by
          field_simp [show r ≠ 0 by linarith, (Real.log_pos one_lt_two).ne']))
      have hvn_r1_pos : 0 < vn (r + 1) := hvn_lc.isEntireWeight.pos (by linarith)
      have hexp := Real.exp_le_exp.mpr hsub_le
      rw [omegaOfWeight_apply, omegaOfWeight_apply, neg_sub_neg, Real.exp_sub,
        Real.exp_log hvn_r1_pos, Real.exp_log (hvn_lc.isEntireWeight.pos hr),
        div_le_iff₀ hvn_r1_pos] at hexp
      exact hexp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hvn_r1_pos.le)
  obtain ⟨hD, hD₀⟩ := entireDiff_of_step_ratio hvn_lc.isEntireWeight hM hstep
  exact ⟨isContinuousEntireDiff_of_weightEquiv hequiv.symm hD,
    isContinuousEntireDiffZero_of_weightEquiv hequiv.symm hD₀⟩

/-- Compactness of differentiation on $H^\infty_v(\mathbb{C})$ for a log-convex weight `v`
satisfying `-\log v(t) = o(t)`. -/
theorem isCompactEntireDiff_of_omega_littleO {v : ℝ → ℝ} (hv : IsLogConvexEntireWeight v)
    (ho : Tendsto (fun t ↦ omegaOfWeight v t / t) atTop (𝓝 0)) :
    IsCompactEntireDiff v hv.isEntireWeight := by
  obtain ⟨hvn_norm, hvn_lc, ⟨r₀, _, heq⟩, hequiv⟩ := normalizeLogConvexEntireWeight_spec v hv
  let vn := normalizeLogConvexEntireWeight v hv
  have hvn_ho : Tendsto (fun t ↦ omegaOfWeight vn t / t) atTop (𝓝 0) := ho.congr'
    (eventually_atTop.mpr ⟨r₀, fun t ht ↦ by
      dsimp only [vn]; rw [omegaOfWeight_apply, omegaOfWeight_apply, heq t ht]⟩)
  obtain ⟨D, hD⟩ := (isContinuousEntireDiff_of_omega_bigO hvn_lc
    (omega_bigO_of_littleO hvn_lc.isEntireWeight hvn_ho)).1
  refine isCompactEntireDiff_of_weightEquiv hequiv.symm ⟨D, hD, isCompactOperator_of_tail_bound D
    fun ε hε ↦ ?_⟩
  let R : ℝ := max (2 / ε) 1; have hRpos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hlim_ratio : Tendsto (fun r : ℝ ↦ (2 * (r + R)) / r) atTop (𝓝 2) := by
    have h0 : Tendsto (fun r : ℝ ↦ 2 + 2 * R / r) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h0
    exact h0.congr' (eventually_atTop.mpr ⟨1, fun r hr ↦ by field_simp [show r ≠ 0 by linarith]⟩)
  have hlim_prod : Tendsto (fun r : ℝ ↦ (R / Real.log 2) * ((2 * (r + R)) / r) *
      (omegaOfWeight vn (2 * (r + R)) / (2 * (r + R)))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hlim_ratio).mul
      (hvn_ho.comp (Tendsto.const_mul_atTop two_pos (tendsto_id.atTop_add tendsto_const_nhds))))
  obtain ⟨R₁, hR₁⟩ :=
    eventually_atTop.mp (hlim_prod.eventually (Iic_mem_nhds (Real.log_pos one_lt_two)))
  refine ⟨max R₁ 1, by positivity, fun f hf z hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_right R₁ 1).trans hz
  have hconv := omega_add_sub_le_of_logConvex hvn_lc hvn_norm hz1 (le_max_right (2 / ε) 1)
  have heq_rhs : (R / (‖z‖ * Real.log 2)) * omegaOfWeight vn (2 * (‖z‖ + R)) = (R / Real.log 2) *
      ((2 * (‖z‖ + R)) / ‖z‖) * (omegaOfWeight vn (2 * (‖z‖ + R)) / (2 * (‖z‖ + R))) := by
    field_simp [show ‖z‖ ≠ 0 by linarith, show 2 * (‖z‖ + R) ≠ 0 by linarith,
      (Real.log_pos one_lt_two).ne']
  have hsub_le := hconv.trans (heq_rhs ▸ hR₁ ‖z‖ ((le_max_left R₁ 1).trans hz))
  have hv_z := hvn_lc.isEntireWeight.pos (norm_nonneg z)
  have hv_zR := hvn_lc.isEntireWeight.pos (add_nonneg (norm_nonneg z) hRpos.le)
  have hexp : vn ‖z‖ / vn (‖z‖ + R) ≤ 2 := by
    have h1 := Real.exp_le_exp.mpr hsub_le
    rwa [omegaOfWeight_apply, omegaOfWeight_apply, neg_sub_neg, Real.exp_sub,
      Real.exp_log hv_zR, Real.exp_log hv_z, Real.exp_log zero_lt_two] at h1
  have hderiv_le := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hRpos
    f.differentiable.diffContOnCl fun w hw ↦ by
      have hwn : ‖w‖ ≤ ‖z‖ + R := by
        have := norm_add_le (w - z) z
        rwa [sub_add_cancel, mem_sphere_iff_norm.mp hw, add_comm] at this
      exact (f.norm_apply_le w).trans (div_le_div₀ zero_le_one hf hv_zR
        (hvn_lc.isEntireWeight.antitoneOn (norm_nonneg w)
          (add_nonneg (norm_nonneg z) hRpos.le) hwn))
  have hR_inv : R⁻¹ ≤ ε / 2 := (inv_le_comm₀ hRpos (half_pos hε)).mpr
    ((le_max_left (2 / ε) 1).trans_eq' (by field_simp [hε.ne']))
  rw [hD f z]
  calc ‖deriv f z‖ * vn ‖z‖ ≤ ((1 / vn (‖z‖ + R)) / R) * vn ‖z‖ :=
        mul_le_mul_of_nonneg_right hderiv_le hv_z.le
    _ = R⁻¹ * (vn ‖z‖ / vn (‖z‖ + R)) := by ring
    _ ≤ (ε / 2) * 2 := mul_le_mul hR_inv hexp (div_nonneg hv_z.le hv_zR.le) (by positivity)
    _ = ε := by ring

/-! ### Section 4: Sequence Characterizations -/

private lemma gevreyOne_div_rpow {M : ℕ → ℝ} (hM : ∀ p, 0 < M p) (p : ℕ) :
    (gevreySeq 1 p / M p) ^ ((p : ℝ)⁻¹) = ((M p / (p.factorial : ℝ)) ^ ((p : ℝ)⁻¹))⁻¹ := by
  rw [gevreySeq_one_eq_factorial, ← Real.inv_rpow (div_nonneg (hM p).le (Nat.cast_nonneg _)),
    inv_div]

/-- Growth domination `gevreySeq 1 ⪯ M` iff `liminf (M_p / p!)^{1/p} > 0`. -/
theorem seqPreceq_gevreyOne_iff {M : ℕ → ℝ} (hM : ∀ p, 0 < M p) :
    SeqPreceq (gevreySeq 1) M ↔
      ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ p ≥ N, c ≤ (M p / (p.factorial : ℝ)) ^ ((p : ℝ)⁻¹) := by
  rw [seqPreceq_iff]; constructor
  · rintro ⟨C, hC, hle⟩; refine ⟨C⁻¹, inv_pos.mpr hC, 1, fun p hp ↦ ?_⟩
    have h1 := hle p hp; rw [gevreyOne_div_rpow hM p] at h1
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos (div_pos (hM p)
      (Nat.cast_pos.mpr (Nat.factorial_pos p))) _) hC).mp h1
  · rintro ⟨c, hc, N, hN⟩
    have hG1 : ∀ p, 0 < gevreySeq 1 p := fun p ↦ by
      rw [gevreySeq_one_eq_factorial]; exact Nat.cast_pos.mpr (Nat.factorial_pos p)
    refine ⟨max c⁻¹ (1 + ∑ k ∈ Finset.range N, (gevreySeq 1 k / M k) ^ ((k : ℝ)⁻¹)),
      lt_of_lt_of_le (inv_pos.mpr hc) (le_max_left _ _), fun p _ ↦ ?_⟩
    by_cases hpN : p < N
    · exact (Finset.single_le_sum (f := fun k ↦ (gevreySeq 1 k / M k) ^ ((k : ℝ)⁻¹))
        (fun k _ ↦ Real.rpow_nonneg (div_nonneg (hG1 k).le (hM k).le) _)
        (Finset.mem_range.mpr hpN)).trans ((le_add_of_nonneg_left zero_le_one).trans
          (le_max_right _ _))
    · rw [gevreyOne_div_rpow hM p]
      exact ((inv_le_inv₀ (Real.rpow_pos_of_pos (div_pos (hM p)
        (Nat.cast_pos.mpr (Nat.factorial_pos p))) _) hc).mpr
        (hN p (not_lt.mp hpN))).trans (le_max_left _ _)

/-- Strict dominance `gevreySeq 1 ◁ M` iff `(M_p / p!)^{1/p} → +∞`. -/
theorem seqTriangle_gevreyOne_iff {M : ℕ → ℝ} (hM : ∀ p, 0 < M p) :
    SeqTriangle (gevreySeq 1) M ↔
      Tendsto (fun p : ℕ ↦ (M p / (p.factorial : ℝ)) ^ ((p : ℝ)⁻¹)) atTop atTop := by
  rw [seqTriangle_iff]; constructor
  · intro hT
    have hpos : ∀ᶠ p : ℕ in atTop, 0 < (gevreySeq 1 p / M p) ^ ((p : ℝ)⁻¹) :=
      eventually_atTop.mpr ⟨1, fun p _ ↦ by
        rw [gevreySeq_one_eq_factorial]
        exact Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) (hM p)) _⟩
    exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hT hpos)).congr' (eventually_atTop.mpr ⟨1, fun p _ ↦ by
        dsimp only [Function.comp_apply]; rw [gevreyOne_div_rpow hM p, inv_inv]⟩)
  · intro htop; exact (tendsto_inv_atTop_zero.comp htop).congr'
      (eventually_atTop.mpr ⟨1, fun p _ ↦ (gevreyOne_div_rpow hM p).symm⟩)

private lemma prod_Icc_natCast_eq_factorial (p : ℕ) :
    ∏ i ∈ Finset.Icc 1 p, (i : ℝ) = (p.factorial : ℝ) := by
  induction p with | zero => simp | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma deriv_monomial_eq {v : ℝ → ℝ} (hv : IsEntireWeight v) (p : ℕ) :
    ∀ z : ℂ, deriv (monomial v hv p) z = ((p : ℂ) • monomial v hv (p - 1)) z := fun z ↦ by
  rw [show (monomial v hv p : ℂ → ℂ) = fun w : ℂ ↦ w ^ p from rfl,
    (hasDerivAt_pow p z).deriv, WeightedEntireInfty.smul_apply, monomial_apply]

/-- `\label{Diffopthm}` (part 1): 5-way characterization of continuity of the differentiation
operator on $H^\infty_{v_M}(\mathbb{C})$ for a log-convex weight sequence `M`. -/
theorem diffop_seqWeight_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    [ IsContinuousEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), -Real.log (seqWeight M t) ≤ C * t + C,
      ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), assocFun M t ≤ C * t + C,
      SeqPreceq (gevreySeq 1) M,
      ∃ c > (0 : ℝ), ∀ p ≥ 1, c ≤ quotSeq M p / (p : ℝ) ].TFAE := by
  have hv := isEntireWeight_seqWeight hM.isWeightSeq
  have h15 : IsContinuousEntireDiff (seqWeight M) hv →
      ∃ c > (0 : ℝ), ∀ p ≥ 1, c ≤ quotSeq M p / (p : ℝ) := by
    rintro ⟨D, hD⟩
    have hDpos : 0 < ‖D‖ := (norm_nonneg D).lt_of_ne' fun h0 ↦ by
      have h1 := hD (monomial (seqWeight M) hv 1) 0
      rw [norm_eq_zero.mp h0, deriv_monomial_eq hv 1 0] at h1
      simp only [zero_apply, WeightedEntireInfty.zero_apply, WeightedEntireInfty.smul_apply,
        monomial_apply] at h1; norm_num at h1
    refine ⟨‖D‖⁻¹, inv_pos.mpr hDpos, fun p hp ↦ ?_⟩
    have hDf : D (monomial (seqWeight M) hv p) = (p : ℂ) • monomial (seqWeight M) hv (p - 1) :=
      WeightedEntireInfty.ext fun z ↦ (hD _ z).trans (deriv_monomial_eq hv p z)
    have hle := D.le_opNorm (monomial (seqWeight M) hv p)
    rw [hDf, norm_smul, Complex.norm_natCast, ← assocWeightSeq_eq_norm_monomial hv (p - 1),
      assocWeightSeq_seqWeight hM (p - 1), ← assocWeightSeq_eq_norm_monomial hv p,
      assocWeightSeq_seqWeight hM p] at hle
    rw [quotSeq_of_pos M hp, le_div_iff₀ (Nat.cast_pos.mpr (by omega)),
      le_div_iff₀ (hM.pos (p - 1)), mul_assoc, inv_mul_le_iff₀ hDpos]; linarith
  have h54 : (∃ c > (0 : ℝ), ∀ p ≥ 1, c ≤ quotSeq M p / (p : ℝ)) →
      SeqPreceq (gevreySeq 1) M := by
    rintro ⟨c, hc, hbd⟩; refine (seqPreceq_iff _ _).mpr ⟨c⁻¹, inv_pos.mpr hc, fun p hp ↦ ?_⟩
    have hprod : c ^ p * (p.factorial : ℝ) ≤ M p := by
      rw [← prod_quotSeq_eq hM.ne_zero hM.zero_eq p, ← prod_Icc_natCast_eq_factorial p]
      have h1 : ∏ i ∈ Finset.Icc 1 p, c * (i : ℝ) ≤ ∏ i ∈ Finset.Icc 1 p, quotSeq M i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦
          (le_div_iff₀ (Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1)).mp
            (hbd i (Finset.mem_Icc.mp hi).1)
      simpa [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc] using h1
    have hdiv : (p.factorial : ℝ) / M p ≤ (c⁻¹) ^ p := by
      rw [inv_pow, div_le_iff₀ (hM.pos p), ← div_eq_inv_mul, le_div_iff₀ (pow_pos hc p)]; linarith
    rw [gevreySeq_one_eq_factorial]
    exact (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (hM.pos p).le) hdiv
      (by positivity)).trans_eq (rpow_inv_nat_pow (inv_nonneg.mpr hc.le) hp)
  have h43 : SeqPreceq (gevreySeq 1) M →
      ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), assocFun M t ≤ C * t + C := fun hpre ↦ by
    have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
    obtain ⟨h, hh, hle⟩ := (seqPreceq_iff_pow_le hG1.pos hM.pos hG1.zero_eq hM.zero_eq).mp hpre
    have hhpos : 0 < h := zero_lt_one.trans_le hh
    refine ⟨h, hh, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp [hhpos.le]
    · have hsup : assocFun M t ≤ assocFun (gevreySeq 1) (h * t) := by
        rw [assocFun_of_pos M htpos]
        refine ciSup_le fun p ↦ (Real.log_le_log (by positivity [hM.pos 0, hM.pos p]) ?_).trans
          (hG1.isWeightSeq.le_assocFun (mul_pos hhpos htpos) p)
        rw [hM.zero_eq, hG1.zero_eq, one_mul, one_mul, mul_pow,
          div_le_div_iff₀ (hM.pos p) (hG1.pos p)]
        exact (mul_le_mul_of_nonneg_left (hle p) (pow_nonneg htpos.le p)).trans_eq (by ring)
      exact hsup.trans ((assocFun_gevreyOne_le (mul_nonneg hhpos.le ht)).trans (by linarith))
  have h23 : (∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), -Real.log (seqWeight M t) ≤ C * t + C) ↔
      ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), assocFun M t ≤ C * t + C := by simp_rw [neg_log_seqWeight]
  have h31 : (∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), assocFun M t ≤ C * t + C) →
      IsContinuousEntireDiff (seqWeight M) hv := fun hO ↦
    (isContinuousEntireDiff_of_omega_bigO (isLogConvexEntireWeight_seqWeight hM.isWeightSeq)
      (by simpa [omegaOfWeight_apply, neg_log_seqWeight] using hO)).1
  tfae_have 1 → 5 := h15; tfae_have 5 → 4 := h54; tfae_have 4 → 3 := h43
  tfae_have 2 ↔ 3 := h23; tfae_have 3 → 1 := h31; tfae_finish

/-- `\label{Diffopthm}` (part 2): 5-way characterization of compactness of the differentiation
operator on $H^\infty_{v_M}(\mathbb{C})$ for a log-convex weight sequence `M`. -/
theorem compact_diffop_seqWeight_tfae {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    [ IsCompactEntireDiff (seqWeight M) (isEntireWeight_seqWeight hM.isWeightSeq),
      Tendsto (fun t ↦ -Real.log (seqWeight M t) / t) atTop (𝓝 0),
      Tendsto (fun t ↦ assocFun M t / t) atTop (𝓝 0),
      SeqTriangle (gevreySeq 1) M,
      Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop atTop ].TFAE := by
  have hv := isEntireWeight_seqWeight hM.isWeightSeq
  have h15 : IsCompactEntireDiff (seqWeight M) hv →
      Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop atTop := by
    rintro ⟨D, hD, hDc⟩
    let f : ℕ → WeightedEntireInfty (seqWeight M) hv :=
      fun p ↦ ((M p : ℂ)⁻¹) • monomial (seqWeight M) hv p
    have hf_norm : ∀ p : ℕ, ‖f p‖ ≤ 1 := fun p ↦ by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hM.pos p).le,
        ← assocWeightSeq_eq_norm_monomial hv p, assocWeightSeq_seqWeight hM p,
        inv_mul_cancel₀ (hM.ne_zero p)]
    have hDf_eq : ∀ p : ℕ, D (f p) =
        ((M p : ℂ)⁻¹ * (p : ℂ)) • monomial (seqWeight M) hv (p - 1) := fun p ↦
      WeightedEntireInfty.ext fun z ↦ by
        rw [hD, show (f p : ℂ → ℂ) = fun w ↦ (M p : ℂ)⁻¹ * w ^ p from rfl,
          ((hasDerivAt_pow p z).const_mul (M p : ℂ)⁻¹).deriv,
          WeightedEntireInfty.smul_apply, monomial_apply]; ring
    have hpt : ∀ z : ℂ, Tendsto (fun p : ℕ ↦ D (f p) z) atTop (𝓝 0) := fun z ↦ by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hM.isWeightSeq.tendsto_root (4 * (‖z‖ + 1))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.mpr ⟨max N 1, fun p hp ↦ ?_⟩)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      have hMp_ge : (4 : ℝ) ^ p * (‖z‖ + 1) ^ p ≤ M p := by
        rw [← mul_pow]; exact (pow_le_pow_left₀ (by positivity)
          (hN p ((le_max_left N 1).trans hp)) p).trans_eq
          (rpow_nat_inv_pow (hM.pos p).le ((le_max_right N 1).trans hp))
      have hzpow : ‖z‖ ^ (p - 1) ≤ (‖z‖ + 1) ^ p := (pow_le_pow_left₀ (norm_nonneg z) (by linarith)
        _).trans (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.sub_le p 1))
      have hp_le2 : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
      rw [hDf_eq p, WeightedEntireInfty.smul_apply, monomial_apply, norm_mul, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (hM.pos p).le, Complex.norm_natCast, norm_pow]
      calc (M p)⁻¹ * (p : ℝ) * ‖z‖ ^ (p - 1)
          ≤ ((4 : ℝ) ^ p * (‖z‖ + 1) ^ p)⁻¹ * (2 : ℝ) ^ p * (‖z‖ + 1) ^ p := by gcongr
        _ = (1 / 2 : ℝ) ^ p := by
            rw [show ((4 : ℝ) ^ p * (‖z‖ + 1) ^ p)⁻¹ * (2 : ℝ) ^ p * (‖z‖ + 1) ^ p =
              ((2 : ℝ) / 4) ^ p * ((‖z‖ + 1) ^ p / (‖z‖ + 1) ^ p) by rw [div_pow]; ring,
              div_self (by positivity), mul_one]
            norm_num
    have hD_norm_zero : Tendsto (fun p : ℕ ↦ ‖D (f p)‖) atTop (𝓝 0) := by
      by_contra hnt; rw [Metric.tendsto_atTop] at hnt; push Not at hnt
      obtain ⟨ε, hε, hfreq⟩ := hnt
      obtain ⟨ψ, hψ_mono, hψ_bd⟩ := extraction_of_frequently_atTop (Filter.frequently_atTop.mpr
        fun N ↦ let ⟨p, hpN, hpε⟩ := hfreq N
          ⟨p, hpN, by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hpε⟩)
      obtain ⟨y, φ, hφ_mono, hφ_lim⟩ := hDc.exists_subseq_tendsto (fun k ↦ hf_norm (ψ k))
      have hy0 : y = 0 := WeightedEntireInfty.ext fun z ↦ tendsto_nhds_unique
        (WeightedEntireInfty.tendsto_apply_of_tendsto hφ_lim z)
        ((hpt z).comp (hψ_mono.comp hφ_mono).tendsto_atTop)
      have hnorm0 : Tendsto (fun k ↦ ‖D (f (ψ (φ k)))‖) atTop (𝓝 0) := by
        simpa [hy0] using hφ_lim.norm
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hnorm0.eventually (Iio_mem_nhds hε))
      linarith [hK K le_rfl, hψ_bd (φ K)]
    have hnorm_eq : ∀ p ≥ 1, ‖D (f p)‖ = (p : ℝ) / quotSeq M p := fun p hp ↦ by
      rw [hDf_eq p, norm_smul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hM.pos p).le, Complex.norm_natCast,
        ← assocWeightSeq_eq_norm_monomial hv (p - 1), assocWeightSeq_seqWeight hM (p - 1),
        quotSeq_of_pos M hp]; field_simp [hM.ne_zero (p - 1)]
    have hpos : ∀ᶠ p : ℕ in atTop, 0 < ‖D (f p)‖ := eventually_atTop.mpr ⟨1, fun p hp ↦ by
      rw [hnorm_eq p hp]; exact div_pos (Nat.cast_pos.mpr hp) (hM.quotSeq_pos p)⟩
    exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hD_norm_zero hpos)).congr' (eventually_atTop.mpr ⟨1, fun p hp ↦ by
        dsimp only [Function.comp_apply]; rw [hnorm_eq p hp, inv_div]⟩)
  have h54 : Tendsto (fun p : ℕ ↦ quotSeq M p / (p : ℝ)) atTop atTop →
      SeqTriangle (gevreySeq 1) M := fun hq ↦ by
    refine (seqTriangle_iff_forall_le isLCWeightSeq_gevreyOne.isWeightSeq.pos hM.pos).mpr
      fun h hh ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hq h⁻¹; let N₁ : ℕ := max N 1
    let C : ℝ := max 1 (∑ k ∈ Finset.range (N₁ + 1), (k.factorial : ℝ) / (h ^ k * M k))
    have hfin : ∀ k ≤ N₁, (k.factorial : ℝ) / (h ^ k * M k) ≤ C := fun k hk ↦
      (Finset.single_le_sum (f := fun j ↦ (j.factorial : ℝ) / (h ^ j * M j))
        (fun j _ ↦ by positivity [hM.pos j])
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
    have hstep : ∀ p ≥ N₁, (p.factorial : ℝ) / (h ^ p * M p) ≤
        (N₁.factorial : ℝ) / (h ^ N₁ * M N₁) := fun p hp ↦ by
      induction hp with | refl => exact le_rfl | @step k hk ih =>
        have hk' := hN (k + 1) ((le_max_left N 1).trans (Nat.le_succ_of_le hk))
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos k)), inv_mul_le_iff₀ hh] at hk'
        have hk1 : (k : ℝ) + 1 ≤ h * quotSeq M (k + 1) := by
          simpa [Nat.cast_add, Nat.cast_one] using hk'
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, show M (k + 1) = M k * quotSeq M (k + 1) by
          rw [quotSeq_succ, mul_div_cancel₀ _ (hM.ne_zero k)]]
        calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) / (h ^ k * h * (M k * quotSeq M (k + 1)))
            = ((k + 1 : ℝ) / (h * quotSeq M (k + 1))) *
                ((k.factorial : ℝ) / (h ^ k * M k)) := by push_cast; ring
          _ ≤ 1 * ((k.factorial : ℝ) / (h ^ k * M k)) := mul_le_mul_of_nonneg_right
              ((div_le_one (mul_pos hh (hM.quotSeq_pos (k + 1)))).mpr hk1)
              (by positivity [hM.pos k])
          _ ≤ (N₁.factorial : ℝ) / (h ^ N₁ * M N₁) := by rw [one_mul]; exact ih
    refine ⟨C, le_max_left _ _, fun p ↦ ?_⟩
    rw [gevreySeq_one_eq_factorial, show C * h ^ p * M p = C * (h ^ p * M p) by ring,
      ← div_le_iff₀ (mul_pos (pow_pos hh p) (hM.pos p))]
    rcases le_or_gt p N₁ with hpN | hpN
    · exact hfin p hpN
    · exact (hstep p hpN.le).trans (hfin N₁ le_rfl)
  have h43 : SeqTriangle (gevreySeq 1) M → Tendsto (fun t ↦ assocFun M t / t) atTop (𝓝 0) := by
    intro hT; rw [Metric.tendsto_atTop]; intro ε hε
    have hG1 := isLCWeightSeq_gevreyOne.isLogConvexWeightSeq
    obtain ⟨C, hC, hle⟩ := (seqTriangle_iff_forall_le hG1.pos hM.pos).mp hT (ε / 2) (half_pos hε)
    refine ⟨max (4 * Real.log C / ε) 1, fun t ht ↦ ?_⟩
    have htpos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
    have hsup : assocFun M t ≤ Real.log C + assocFun (gevreySeq 1) ((ε / 2) * t) := by
      rw [assocFun_of_pos M htpos]; refine ciSup_le fun p ↦ ?_
      have hterm : Real.log (M 0 * t ^ p / M p) ≤
          Real.log C + Real.log (gevreySeq 1 0 * ((ε / 2) * t) ^ p / gevreySeq 1 p) := by
        rw [← Real.log_mul (by positivity [hC]) (by positivity [hG1.pos 0, hG1.pos p])]
        refine Real.log_le_log (by positivity [hM.pos 0, hM.pos p]) ?_
        rw [hM.zero_eq, hG1.zero_eq, one_mul, one_mul, mul_pow, mul_div_assoc',
          div_le_div_iff₀ (hM.pos p) (hG1.pos p)]
        exact (mul_le_mul_of_nonneg_left (hle p) (pow_nonneg htpos.le p)).trans_eq (by ring)
      exact hterm.trans
        (by gcongr; exact hG1.isWeightSeq.le_assocFun (mul_pos (half_pos hε) htpos) p)
    have hbd : assocFun M t ≤ Real.log C + (ε / 2) * t :=
      hsup.trans (by gcongr; exact assocFun_gevreyOne_le (by positivity))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hM.isWeightSeq.assocFun_nonneg t)
      htpos.le)]
    have hlog_div : Real.log C / t ≤ ε / 4 := by
      have h2 := (div_le_iff₀ hε).mp ((le_max_left _ _).trans ht); rw [div_le_iff₀ htpos]; linarith
    calc assocFun M t / t ≤ (Real.log C + (ε / 2) * t) / t :=
          div_le_div_of_nonneg_right hbd htpos.le
      _ = Real.log C / t + ε / 2 := by rw [add_div, mul_div_cancel_right₀ _ htpos.ne']
      _ < ε := by linarith
  have h23 : Tendsto (fun t ↦ -Real.log (seqWeight M t) / t) atTop (𝓝 0) ↔
      Tendsto (fun t ↦ assocFun M t / t) atTop (𝓝 0) := by simp_rw [neg_log_seqWeight]
  have h31 : Tendsto (fun t ↦ assocFun M t / t) atTop (𝓝 0) →
      IsCompactEntireDiff (seqWeight M) hv := fun ho ↦
    isCompactEntireDiff_of_omega_littleO (isLogConvexEntireWeight_seqWeight hM.isWeightSeq)
      (by simpa [omegaOfWeight_apply, neg_log_seqWeight] using ho)
  tfae_have 1 → 5 := h15; tfae_have 5 → 4 := h54; tfae_have 4 → 3 := h43
  tfae_have 2 ↔ 3 := h23; tfae_have 3 → 1 := h31; tfae_finish

/-- `\label{Diffopthmrem}` (O-growth invariance): `-\log v(t) = O(t)` is invariant under
`powWeight v c` (`c > 0`) and `dilateWeight v c` (`c > 0`). -/
theorem omega_bigO_pow_dilate_tfae {v : ℝ → ℝ} (hv : ∀ t ≥ (0 : ℝ), 0 < v t) :
    [ ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight v t ≤ C * t + C,
      ∀ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight (powWeight v c) t ≤ C * t + C,
      ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight (powWeight v c) t ≤ C * t + C,
      ∀ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight (dilateWeight v c) t ≤ C * t + C,
      ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        omegaOfWeight (dilateWeight v c) t ≤ C * t + C ].TFAE := by
  have hpow : ∀ {c t : ℝ}, 0 ≤ t →
      omegaOfWeight (powWeight v c) t = c * omegaOfWeight v t := fun {c t} ht ↦ by
    simp only [omegaOfWeight_apply, powWeight_apply, Real.log_rpow (hv t ht)]; ring
  have h12 : (∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight v t ≤ C * t + C) →
      ∀ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        omegaOfWeight (powWeight v c) t ≤ C * t + C := by
    rintro ⟨C, _, hbd⟩ c hc; refine ⟨max (c * C) 1, le_max_right _ _, fun t ht ↦ ?_⟩
    rw [hpow ht]; have h1 := mul_le_mul_of_nonneg_left (hbd t ht) hc.le
    nlinarith [le_max_left (c * C) 1]
  have h31 : (∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      omegaOfWeight (powWeight v c) t ≤ C * t + C) →
      ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight v t ≤ C * t + C := by
    rintro ⟨c, hc, C, _, hbd⟩; refine ⟨max (c⁻¹ * C) 1, le_max_right _ _, fun t ht ↦ ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hpow ht ▸ hbd t ht) (inv_nonneg.mpr hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1; nlinarith [le_max_left (c⁻¹ * C) 1]
  have h14 : (∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight v t ≤ C * t + C) →
      ∀ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
        omegaOfWeight (dilateWeight v c) t ≤ C * t + C := by
    rintro ⟨C, hC, hbd⟩ c hc; refine ⟨max (C * c) C, hC.trans (le_max_right _ _), fun t ht ↦ ?_⟩
    simp only [omegaOfWeight_apply, dilateWeight_apply]
    calc -Real.log (v (c * t)) ≤ C * (c * t) + C := hbd (c * t) (mul_nonneg hc.le ht)
      _ = (C * c) * t + C := by ring
      _ ≤ max (C * c) C * t + max (C * c) C :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ht) (le_max_right _ _)
  have h51 : (∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ),
      omegaOfWeight (dilateWeight v c) t ≤ C * t + C) →
      ∃ C ≥ (1 : ℝ), ∀ t ≥ (0 : ℝ), omegaOfWeight v t ≤ C * t + C := by
    rintro ⟨c, hc, C, hC, hbd⟩; refine ⟨max (C / c) C, hC.trans (le_max_right _ _), fun t ht ↦ ?_⟩
    have h1 := hbd (t / c) (div_nonneg ht hc.le)
    simp only [omegaOfWeight_apply, dilateWeight_apply, mul_div_cancel₀ _ hc.ne'] at h1
    calc -Real.log (v t) ≤ C * (t / c) + C := h1
      _ = (C / c) * t + C := by ring
      _ ≤ max (C / c) C * t + max (C / c) C :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ht) (le_max_right _ _)
  tfae_have 1 → 2 := h12; tfae_have 2 → 3 := fun h ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩
  tfae_have 3 → 1 := h31; tfae_have 1 → 4 := h14
  tfae_have 4 → 5 := fun h ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩; tfae_have 5 → 1 := h51; tfae_finish

/-- `\label{Diffopthmrem}` (o-growth invariance): `-\log v(t) = o(t)` is invariant under
`powWeight v c` (`c > 0`) and `dilateWeight v c` (`c > 0`). -/
theorem omega_littleO_pow_dilate_tfae {v : ℝ → ℝ} (hv : ∀ t ≥ (0 : ℝ), 0 < v t) :
    [ Tendsto (fun t ↦ omegaOfWeight v t / t) atTop (𝓝 0),
      ∀ c > (0 : ℝ), Tendsto (fun t ↦ omegaOfWeight (powWeight v c) t / t) atTop (𝓝 0),
      ∃ c > (0 : ℝ), Tendsto (fun t ↦ omegaOfWeight (powWeight v c) t / t) atTop (𝓝 0),
      ∀ c > (0 : ℝ),
        Tendsto (fun t ↦ omegaOfWeight (dilateWeight v c) t / t) atTop (𝓝 0),
      ∃ c > (0 : ℝ),
        Tendsto (fun t ↦ omegaOfWeight (dilateWeight v c) t / t) atTop (𝓝 0) ].TFAE := by
  have hpow : ∀ c t, 0 ≤ t →
      omegaOfWeight (powWeight v c) t / t = c * (omegaOfWeight v t / t) := fun c t ht ↦ by
    simp only [omegaOfWeight_apply, powWeight_apply, Real.log_rpow (hv t ht)]; ring
  have hdil : ∀ {c : ℝ}, c ≠ 0 → ∀ t,
      omegaOfWeight (dilateWeight v c) t / t = c * (omegaOfWeight v (c * t) / (c * t)) :=
    fun hc t ↦ by simp only [omegaOfWeight_apply, dilateWeight_apply]; field_simp [hc]
  have h12 : Tendsto (fun t ↦ omegaOfWeight v t / t) atTop (𝓝 0) →
      ∀ c > (0 : ℝ), Tendsto (fun t ↦ omegaOfWeight (powWeight v c) t / t) atTop (𝓝 0) :=
    fun h c _ ↦ (show Tendsto (fun t ↦ c * (omegaOfWeight v t / t)) atTop (𝓝 0) by
      simpa only [mul_zero] using h.const_mul c).congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (hpow c t ht).symm⟩)
  have h31 : (∃ c > (0 : ℝ), Tendsto (fun t ↦ omegaOfWeight (powWeight v c) t / t) atTop (𝓝 0)) →
      Tendsto (fun t ↦ omegaOfWeight v t / t) atTop (𝓝 0) := by
    rintro ⟨c, hc, h⟩
    refine (show Tendsto (fun t ↦ c⁻¹ * (omegaOfWeight (powWeight v c) t / t)) atTop (𝓝 0) by
      simpa only [mul_zero] using h.const_mul c⁻¹).congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    rw [hpow c t ht, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have h14 : Tendsto (fun t ↦ omegaOfWeight v t / t) atTop (𝓝 0) →
      ∀ c > (0 : ℝ), Tendsto (fun t ↦ omegaOfWeight (dilateWeight v c) t / t) atTop (𝓝 0) :=
    fun h c hc ↦ (show Tendsto (fun t ↦ c * (omegaOfWeight v (c * t) / (c * t))) atTop (𝓝 0) by
      simpa only [Function.comp_def, id_eq, mul_zero] using
        (h.comp (Tendsto.const_mul_atTop hc tendsto_id)).const_mul c).congr'
      (eventually_atTop.mpr ⟨1, fun t _ ↦ (hdil hc.ne' t).symm⟩)
  have h51 : (∃ c > (0 : ℝ), Tendsto (fun t ↦ omegaOfWeight (dilateWeight v c) t / t) atTop (𝓝 0)) →
      Tendsto (fun t ↦ omegaOfWeight v t / t) atTop (𝓝 0) := by
    rintro ⟨c, hc, h⟩
    refine (show Tendsto (fun t ↦ c⁻¹ * (omegaOfWeight (dilateWeight v c) (c⁻¹ * t) / (c⁻¹ * t)))
        atTop (𝓝 0) by
      simpa only [Function.comp_def, id_eq, mul_zero] using
        (h.comp (Tendsto.const_mul_atTop (inv_pos.mpr hc) tendsto_id)).const_mul c⁻¹).congr'
      (eventually_atTop.mpr ⟨1, fun t _ ↦ by
        simp only [omegaOfWeight_apply, dilateWeight_apply, ← mul_assoc, mul_inv_cancel₀ hc.ne',
          one_mul]; field_simp [hc.ne']⟩)
  tfae_have 1 → 2 := h12; tfae_have 2 → 3 := fun h ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩
  tfae_have 3 → 1 := h31; tfae_have 1 → 4 := h14
  tfae_have 4 → 5 := fun h ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩; tfae_have 5 → 1 := h51; tfae_finish

/-- `\label{Diffopthmrem}`: strong logarithmic convexity is invariant under positive exponential
scaling `scaleSeq M c`. -/
theorem isStronglyLogConvexSeq_scaleSeq_iff {M : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    IsStronglyLogConvexSeq (scaleSeq M c) ↔ IsStronglyLogConvexSeq M :=
  ⟨fun h ↦ (by
      ext p; rw [scaleSeq_apply, scaleSeq_apply, ← mul_assoc, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero p hc.ne'), one_mul] :
      scaleSeq (scaleSeq M c) c⁻¹ = M) ▸ isStronglyLogConvexSeq_scaleSeq h (inv_pos.mpr hc),
    fun h ↦ isStronglyLogConvexSeq_scaleSeq h hc⟩

/-- Concrete witness: differentiation is continuous on $H^\infty_{v_{G^1}}(\mathbb{C})$ and
$H^0_{v_{G^1}}(\mathbb{C})$ for the Gevrey-1 weight sequence `gevreySeq 1`. -/
theorem isContinuousEntireDiff_gevreyOne :
    IsContinuousEntireDiff (seqWeight (gevreySeq 1))
        (isEntireWeight_seqWeight isLCWeightSeq_gevreyOne.isWeightSeq) ∧
      IsContinuousEntireDiffZero (seqWeight (gevreySeq 1))
        (isEntireWeight_seqWeight isLCWeightSeq_gevreyOne.isWeightSeq) :=
  isContinuousEntireDiff_of_omega_bigO
    (isLogConvexEntireWeight_seqWeight isLCWeightSeq_gevreyOne.isWeightSeq)
    ⟨1, le_rfl, fun t ht ↦ by
      simpa [omegaOfWeight_apply, neg_log_seqWeight] using
        (assocFun_gevreyOne_le ht).trans (by linarith)⟩

/-- Negative sharpness witness: differentiation is not compact on
$H^\infty_{v_{G^1}}(\mathbb{C})$. -/
theorem not_isCompactEntireDiff_gevreyOne :
    ¬ IsCompactEntireDiff (seqWeight (gevreySeq 1))
      (isEntireWeight_seqWeight isLCWeightSeq_gevreyOne.isWeightSeq) := by
  intro hcomp
  have htop := ((compact_diffop_seqWeight_tfae
    isLCWeightSeq_gevreyOne.isLogConvexWeightSeq).out 1 5).mp hcomp
  obtain ⟨p, hp⟩ := tendsto_atTop_atTop.mp htop 2
  have h1 := hp (max p 1) (le_max_left p 1)
  rw [quotSeq_gevreySeq 1 (le_max_right p 1), Real.rpow_one,
    div_self (Nat.cast_ne_zero.mpr (by omega))] at h1; linarith

/-- Concrete witness: differentiation is compact on $H^\infty_{v_{G^2}}(\mathbb{C})$ for the
Gevrey-2 weight sequence `gevreySeq 2`. -/
theorem isCompactEntireDiff_gevreyTwo :
    IsCompactEntireDiff (seqWeight (gevreySeq 2))
      (isEntireWeight_seqWeight (isLCWeightSeq_gevreySeq zero_lt_two).isWeightSeq) := by
  refine ((compact_diffop_seqWeight_tfae
    (isLCWeightSeq_gevreySeq zero_lt_two).isLogConvexWeightSeq).out 1 5).mpr ?_
  refine tendsto_natCast_atTop_atTop.congr' (eventually_atTop.mpr ⟨1, fun p hp ↦ ?_⟩)
  dsimp only
  rw [quotSeq_gevreySeq 2 hp, Real.rpow_two, sq,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]

end Papers.arxiv_2610_11902
