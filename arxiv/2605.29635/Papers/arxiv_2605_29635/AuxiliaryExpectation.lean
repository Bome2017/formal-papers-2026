module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635, https://arxiv.org/abs/2605.29635. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29635.AuxiliaryLemmas
public import Papers.arxiv_2605_29635.MoreauWeakConvex

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Expectation Bounds, Trajectory Integrability, and Repaired Lemmas C.5–C.6 (`arXiv:2605.29635`)

This module formalizes randomized-output integration helpers, proximal/Jacobian continuity and
trajectory `L²`/potential integrability, an explicit nonconstant-`μ_k` counterexample to the
literal inequality of Lemma C.5, and the repaired weighted-error and constant-`μ` expectation
bounds of Lemmas C.5–C.6 from Appendix C.3 (`sections/appendices/complexity_analysis.tex:436-536`)
of Luxuan Li, Chunfeng Cui, and Xiao Wang, *"MoSSP: A Momentum-Based Single-Loop Stochastic
Penalty Method for Nonconvex Constrained DC-Regularized Optimization"* (`arXiv:2605.29635`),
under standard Lean axioms.

## Formalization notes

Lemma C.5 (`sections/appendices/complexity_analysis.tex:436-491`) drops the factor `μ_k / μ_K ≥ 1`
when bounding `μ_k / μ_k` by `1` in the `‖e^k‖²` term, and Lemma C.6 (`:494-536`) inherits this
omission. `exists_lemmaC5_nonconstant_mu_counterexample` refutes the literal nonconstant-`μ`
claim; `*_weighted` and `*_const_mu` prove the sharp weighted-error and constant-`μ` bounds. See
`Papers/arxiv_2605_29635/README.md` under `## Formalization Notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open Filter MeasureTheory ProbabilityTheory Set Topology VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### 1. Randomized Output Integration Helpers -/

section RandomizedOutput

private lemma stronglyMeasurable_fin_app {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {K : ℕ} (G : Fin K → Ω → E)
    (hG : ∀ j : Fin K, StronglyMeasurable (G j)) :
    StronglyMeasurable (fun p : Ω × Fin K ↦ G p.2 p.1) := by
  have hsum : (fun p : Ω × Fin K ↦ G p.2 p.1) =
      ∑ j : Fin K, fun p : Ω × Fin K ↦ if p.2 = j then G j p.1 else 0 := by
    funext p; simp
  rw [hsum]
  refine Finset.stronglyMeasurable_sum _ fun j _ ↦ StronglyMeasurable.ite
    (measurable_snd (measurableSet_singleton j)) ((hG j).comp_measurable measurable_fst)
    stronglyMeasurable_zero

/-- Integrability of `(ω, R) ↦ F R.val ω` for `randomizedOutputMeasure P K`. -/
theorem integrable_randomizedOutputMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {F : ℕ → Ω → E} (hF : ∀ k < K, Integrable (F k) P) :
    Integrable (fun p : Ω × Fin K ↦ F p.2.val p.1) (randomizedOutputMeasure P K) := by
  let ν : Measure (Fin K) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hK⟩, Set.mem_univ _⟩
  let G : Fin K → Ω → E := fun j ↦ (hF j.val j.isLt).aestronglyMeasurable.mk (F j.val)
  have hae : (fun p : Ω × Fin K ↦ F p.2.val p.1) =ᵐ[P.prod ν] fun p ↦ G p.2 p.1 := by
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin K, F j.val ω = G j ω :=
      ae_all_iff.mpr fun j ↦ (hF j.val j.isLt).aestronglyMeasurable.ae_eq_mk
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall] with p hp; exact hp p.2
  have haesm := (stronglyMeasurable_fin_app G fun j ↦
    (hF j.val j.isLt).aestronglyMeasurable.stronglyMeasurable_mk).aestronglyMeasurable.congr
    hae.symm
  rw [randomizedOutputMeasure_def, MeasureTheory.integrable_prod_iff' haesm]
  exact ⟨Filter.Eventually.of_forall fun j ↦ hF j.val j.isLt, Integrable.of_finite⟩

/-- Vector-valued expectation identity for `randomizedOutputMeasure P K`. -/
theorem integral_randomizedOutputMeasure_smul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) {F : ℕ → Ω → E}
    (hF : ∀ k < K, Integrable (F k) P) :
    ∫ p, F p.2.val p.1 ∂(randomizedOutputMeasure P K) =
      (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, ∫ ω, F k ω ∂P := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hK⟩, Set.mem_univ _⟩
  have hInt := integrable_randomizedOutputMeasure hK hF
  rw [randomizedOutputMeasure_def] at hInt ⊢
  rw [MeasureTheory.integral_prod_symm _ hInt,
    MeasureTheory.integral_fintype Integrable.of_finite]
  have hmeas : ∀ j : Fin K,
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))).real {j} = (K : ℝ)⁻¹ := fun j ↦ by
    rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
      Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  simp_rw [hmeas, ← Finset.smul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k ↦ ∫ ω, F k ω ∂P) K

/-- Expectation identity `𝔼_{(ω, R)}[F R ω] = K⁻¹ ∑_{k=0}^{K-1} 𝔼[F k]` for
`randomizedOutputMeasure P K`. -/
theorem integral_randomizedOutputMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {F : ℕ → Ω → ℝ} (hF : ∀ k < K, Integrable (F k) P) :
    ∫ p, F p.2.val p.1 ∂(randomizedOutputMeasure P K) =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, F k ω ∂P := by
  simpa [smul_eq_mul] using integral_randomizedOutputMeasure_smul hK hF

/-- Almost-everywhere transfer from `∀ k < K, ∀ᵐ ω ∂P, R k ω` to `randomizedOutputMeasure P K`. -/
theorem ae_randomizedOutputMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} {R : ℕ → Ω → Prop} (hR : ∀ k < K, ∀ᵐ ω ∂P, R k ω) :
    ∀ᵐ p ∂(randomizedOutputMeasure P K), R p.2.val p.1 := by
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin K, R j.val ω := ae_all_iff.mpr fun j ↦ hR j.val j.isLt
  rw [randomizedOutputMeasure_def]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall] with p hp; exact hp p.2

end RandomizedOutput

/-! ### 2. Regularity, Continuity, Boundedness & Trajectory `L²`/Potential Integrability -/

section RegularityAndIntegrability

private lemma realToEReal_convex_epigraph' {n : ℕ} {g : PrimalSpace n → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : Convex ℝ (VariationalAnalysis.epigraph (realToEReal g)) := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  rw [VariationalAnalysis.mem_epigraph_iff] at hx₁ hx₂ ⊢
  simp only [realToEReal_apply, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at hx₁ hx₂ ⊢
  exact (hg.2 trivial trivial ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb))

private lemma realToEReal_lsc' {n : ℕ} {g : PrimalSpace n → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : LowerSemicontinuous (realToEReal g) := by
  have hg_cont : Continuous g := by rw [← continuousOn_univ]; exact hg.continuousOn isOpen_univ
  rw [show realToEReal g = fun x ↦ (g x : EReal) from funext (realToEReal_apply g)]
  exact (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous

private lemma realToEReal_isProper' {n : ℕ} (g : PrimalSpace n → ℝ) :
    TauCeti.IsProper (realToEReal g) := by
  rw [show realToEReal g = fun x ↦ (g x : EReal) from funext (realToEReal_apply g)]
  exact TauCeti.isProper_coe g

/-- Every iterate `wSeq k ω` remains in `dom h` when `wSeq 0 ω` does. -/
theorem apply_wSeq_fst_ne_top {n : ℕ} {Ω : Type*}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {μ : ℕ → ℝ} {β : ℝ}
    {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (VariationalAnalysis.epigraph h)) (hμ : ∀ k, 0 < μ k)
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω)) :
    ∀ k ω, h (wSeq k ω).fst ≠ ⊤ := fun k ↦ by
  induction k with
  | zero => exact hw₀
  | succ k _ =>
      intro ω; rw [hwSucc k ω]
      exact apply_mosspJointStep_fst_ne_top hprop hlsc hconv (hμ k) β (wSeq k ω) (GSeq k ω)

private lemma joint_fst_norm_le {n : ℕ} (w : JointSpace n) : ‖w.fst‖ ≤ ‖w‖ := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 w
  nlinarith [norm_nonneg w, norm_nonneg w.fst, sq_nonneg ‖w.snd‖]

private lemma joint_snd_norm_le {n : ℕ} (w : JointSpace n) : ‖w.snd‖ ≤ ‖w‖ := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 w
  nlinarith [norm_nonneg w, norm_nonneg w.snd, sq_nonneg ‖w.fst‖]

private lemma memLp_fst_of_memLp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → JointSpace n} (hw_meas : Measurable w) (hw_mem : MemLp w 2 P) :
    Measurable (fun ω ↦ (w ω).fst) ∧ MemLp (fun ω ↦ (w ω).fst) 2 P := by
  have hofLp := WithLp.prod_continuous_ofLp 2 (PrimalSpace n) (PrimalSpace n)
  have hm : Measurable (fun ω ↦ (w ω).fst) := (continuous_fst.comp hofLp).measurable.comp hw_meas
  exact ⟨hm, hw_mem.norm.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ joint_fst_norm_le (w ω))⟩

/-- Integrability of the smoothing drift `Δ_{k+1}` when `wSeq (k + 1)` is measurable in `L²`. -/
theorem integrable_smoothingDrift_of_step {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : ℕ → ℝ} (C : ℝ) {wSeq : ℕ → Ω → JointSpace n} {k : ℕ}
    (hw_meas : Measurable (wSeq (k + 1))) (hw_mem : MemLp (wSeq (k + 1)) 2 P) :
    Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) P := by
  have hofLp := WithLp.prod_continuous_ofLp 2 (PrimalSpace n) (PrimalSpace n)
  have hd_mem : MemLp (fun ω ↦ (wSeq (k + 1) ω).fst - (wSeq (k + 1) ω).snd) 2 P := by
    refine (hw_mem.norm.const_mul 2).mono'
      (((continuous_fst.comp hofLp).sub (continuous_snd.comp hofLp)).measurable.comp
        hw_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 := joint_fst_norm_le (wSeq (k + 1) ω)
    have h2 := joint_snd_norm_le (wSeq (k + 1) ω)
    exact (norm_sub_le _ _).trans (by linarith)
  rw [show (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) =
    fun ω ↦ |μ k - μ (k + 1)| / (2 * μ (k + 1) ^ 2) *
      (C ^ 2 + ‖(wSeq (k + 1) ω).fst - (wSeq (k + 1) ω).snd‖ ^ 2) from
    funext fun ω ↦ smoothingDrift_def _ _ _ _]
  exact ((integrable_const (C ^ 2)).add
    ((memLp_two_iff_integrable_sq_norm hd_mem.aestronglyMeasurable).mp hd_mem)).const_mul _

private lemma smooth_le_inv_two_mul {ρ₀ L_f G C L_c ρ_k μ_k : ℝ}
    (hμ_k : 0 < μ_k) (hμL : μ_k * penaltySmoothConst ρ_k ρ₀ L_f G C L_c ≤ 1 / 4) :
    penaltySmoothConst ρ_k ρ₀ L_f G C L_c ≤ (2 * μ_k)⁻¹ := by
  have h2μ : 0 < 2 * μ_k := by linarith
  rw [← one_div, le_div_iff₀ h2μ]; linarith

variable {n m : ℕ} {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
  {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {L_f L_c C G : ℝ}

/-- Under `HasBoundedSmoothComponents`, `proxOp μ h` is `1`-Lipschitz for `0 < μ`. -/
theorem lipschitzWith_proxOp_h_of_Ass {μ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hμ : 0 < μ) :
    LipschitzWith 1 (proxOp μ h) :=
  lipschitzWith_proxOp_of_convex hAss.proper_h hAss.lsc_h hAss.convex_h hμ

/-- Under `HasBoundedSmoothComponents`, `proxOp μ (realToEReal g)` is `1`-Lipschitz for
`0 < μ`. -/
theorem lipschitzWith_proxOp_g_of_Ass {μ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hμ : 0 < μ) :
    LipschitzWith 1 (proxOp μ (realToEReal g)) :=
  lipschitzWith_proxOp_of_convex (realToEReal_isProper' g) (realToEReal_lsc' hAss.convex_g)
    (realToEReal_convex_epigraph' hAss.convex_g) hμ

/-- Joint continuity of `(w, G_est) ↦ mosspJointStep h g μ β w G_est` for `0 < μ`. -/
theorem continuous_mosspJointStep {μ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hμ : 0 < μ)
    (β : ℝ) : Continuous (Function.uncurry (mosspJointStep h g μ β)) := by
  have h_snd : Continuous (fun p : JointSpace n × PrimalSpace n ↦ p.1.snd) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 (PrimalSpace n) (PrimalSpace n)).comp
      continuous_fst)
  have h_xNext : Continuous (fun p : JointSpace n × PrimalSpace n ↦
      mosspStepX h μ p.1.snd p.2) := by
    rw [show (fun p : JointSpace n × PrimalSpace n ↦ mosspStepX h μ p.1.snd p.2) =
      fun p ↦ proxOp μ h (p.1.snd - μ • p.2) from funext fun p ↦ mosspStepX_apply h μ _ _]
    exact (lipschitzWith_proxOp_h_of_Ass hAss hμ).continuous.comp
      (h_snd.sub (continuous_snd.const_smul μ))
  have h_zNext : Continuous (fun p : JointSpace n × PrimalSpace n ↦
      mosspStepZ g μ β p.1.snd (mosspStepX h μ p.1.snd p.2)) := by
    rw [show (fun p : JointSpace n × PrimalSpace n ↦
        mosspStepZ g μ β p.1.snd (mosspStepX h μ p.1.snd p.2)) =
      fun p ↦ p.1.snd - β • (proxOp μ (realToEReal g) p.1.snd - mosspStepX h μ p.1.snd p.2)
      from funext fun p ↦ mosspStepZ_apply g μ β p.1.snd _]
    exact h_snd.sub
      ((((lipschitzWith_proxOp_g_of_Ass hAss hμ).continuous.comp h_snd).sub h_xNext).const_smul β)
  rw [show Function.uncurry (mosspJointStep h g μ β) = fun p ↦ WithLp.toLp 2
      (mosspStepX h μ p.1.snd p.2, mosspStepZ g μ β p.1.snd (mosspStepX h μ p.1.snd p.2)) from
    funext fun p ↦ by rw [Function.uncurry_apply_pair, mosspJointStep_def, mkJoint_def]]
  exact (WithLp.prod_continuous_toLp 2 (PrimalSpace n) (PrimalSpace n)).comp
    (h_xNext.prodMk h_zNext)

/-- Continuity of `x ↦ ∇c(x) c(x)` under `HasBoundedSmoothComponents`. -/
theorem continuous_constraintAdjoint_self
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) :
    Continuous (fun x ↦ constraintAdjoint c x (c x)) := by
  have hadj_lip : LipschitzWith (Real.toNNReal L_c) (constraintAdjoint c) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal L_c hAss.nonneg_Lc, dist_eq_norm, dist_eq_norm]
      exact hAss.lip_adj_c x y
  exact hadj_lip.continuous.clm_apply hAss.diff_c.continuous

/-- Uniform norm bound `‖∇c(x) c(x)‖ ≤ G * C` under `HasBoundedSmoothComponents`. -/
theorem norm_constraintAdjoint_self_le
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (x : PrimalSpace n) : ‖constraintAdjoint c x (c x)‖ ≤ G * C :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hAss.bound_adj_c x) (hAss.bound_c x) (norm_nonneg _) hAss.pos_G.le)

/-- Uniform gradient bound `‖∇Q_ρ(x)‖ ≤ G + ρ * (G * C)` for `0 ≤ ρ`. -/
theorem norm_grad_quadPenalty_le {ρ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hρ : 0 ≤ ρ)
    (x : PrimalSpace n) : ‖∇ (quadPenalty f c ρ) x‖ ≤ G + ρ * (G * C) := by
  rw [gradient_quadPenalty hAss.diff_f hAss.diff_c ρ x]
  calc ‖∇ f x + ρ • constraintAdjoint c x (c x)‖
      ≤ ‖∇ f x‖ + ρ * ‖constraintAdjoint c x (c x)‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hρ])
    _ ≤ G + ρ * (G * C) := add_le_add (hAss.bound_grad_f x)
        (mul_le_mul_of_nonneg_left (norm_constraintAdjoint_self_le hAss x) hρ)

/-- Lower bound `g z - G² μ / 2 ≤ 𝓜_{μ g}(z)` for convex `G`-Lipschitz `g` and `0 < μ`. -/
theorem moreauEnv_g_ge_sub {μ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hμ : 0 < μ)
    (z : PrimalSpace n) : g z - G ^ 2 * μ / 2 ≤ moreauEnv μ (realToEReal g) z := by
  have heq := moreauEnv_eq_toReal_add_div_of_convex (realToEReal_isProper' g)
    (realToEReal_lsc' hAss.convex_g) (realToEReal_convex_epigraph' hAss.convex_g) hμ z
  set p := proxOp μ (realToEReal g) z
  have hlip : g z - g p ≤ G * ‖z - p‖ :=
    (abs_sub_le_iff.mp (lipschitz_g_of_hasBoundedSmoothComponents hAss z p)).1
  have hyoung : G * ‖z - p‖ ≤ ‖z - p‖ ^ 2 / (2 * μ) + G ^ 2 * μ / 2 := by
    have hsq : 0 ≤ (‖z - p‖ - G * μ) ^ 2 := sq_nonneg _
    have hdiv : (2 * μ) * (‖z - p‖ ^ 2 / (2 * μ) + G ^ 2 * μ / 2) =
        ‖z - p‖ ^ 2 + (2 * μ) * (G ^ 2 * μ / 2) := by field_simp
    nlinarith
  rw [heq, show (realToEReal g p).toReal = g p by simp [realToEReal_apply]]; linarith

/-- Absolute value bound `|𝓜_{μ g}(z)| ≤ |g z| + G² μ / 2` for `0 < μ`. -/
theorem abs_moreauEnv_g_le {μ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hμ : 0 < μ)
    (z : PrimalSpace n) : |moreauEnv μ (realToEReal g) z| ≤ |g z| + G ^ 2 * μ / 2 := by
  have hup : moreauEnv μ (realToEReal g) z ≤ g z := by
    simpa [realToEReal_apply] using (global_bound_toReal (realToEReal_isProper' g)
      (realToEReal_lsc' hAss.convex_g) ((isWeaklyConvexEReal_zero_iff (realToEReal g)).mpr
        (realToEReal_convex_epigraph' hAss.convex_g)) hμ (by simp) (z := z)
      (by simp [realToEReal_apply])).2
  have hlo := moreauEnv_g_ge_sub hAss hμ z
  exact abs_le.mpr ⟨by linarith [neg_abs_le (g z)], by linarith [le_abs_self (g z)]⟩

/-- Initial potential excess bound at `w₀ = mkJoint x₀ x₀`. -/
theorem potentialVal_w0_sub_lowerBound_le {ρ μ μBar : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hμ : 0 < μ) (x₀ : PrimalSpace n) :
    potentialVal f c h g ρ μ (mkJoint x₀ x₀) - potentialLowerBound f h g G μBar ≤
      (f x₀ + (h x₀).toReal - g x₀ - primalInf f h g) +
        ρ / 2 * ‖c x₀‖ ^ 2 + G ^ 2 * (μ + μBar) / 2 := by
  have hm := moreauEnv_g_ge_sub hAss hμ x₀
  rw [potentialVal_def, potentialLowerBound_def, mkJoint_fst, mkJoint_snd, quadPenalty_apply,
    sub_self, norm_zero, zero_pow two_ne_zero, zero_div]
  linarith

private lemma memLp_prox_g_of_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {μ : ℝ} (hμ : 0 < μ) {w : Ω → JointSpace n} (hw_meas : Measurable w)
    (hw_mem : MemLp w 2 P) :
    Measurable (fun ω ↦ proxOp μ (realToEReal g) (w ω).snd) ∧
      MemLp (fun ω ↦ proxOp μ (realToEReal g) (w ω).snd) 2 P := by
  have hlip := lipschitzWith_proxOp_g_of_Ass hAss hμ
  have hm : Measurable (fun ω ↦ proxOp μ (realToEReal g) (w ω).snd) :=
    (hlip.continuous.comp (continuous_snd.comp
      (WithLp.prod_continuous_ofLp 2 (PrimalSpace n) (PrimalSpace n)))).measurable.comp hw_meas
  let y₀ := proxOp μ (realToEReal g) 0
  refine ⟨hm, ((memLp_const ‖y₀‖).add hw_mem.norm).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
  have h1 : ‖proxOp μ (realToEReal g) (w ω).snd - y₀‖ ≤ ‖(w ω).snd‖ := by
    simpa [y₀, dist_eq_norm] using hlip.dist_le_mul (w ω).snd 0
  have hbd : ‖proxOp μ (realToEReal g) (w ω).snd‖ ≤ ‖y₀‖ + ‖w ω‖ := by
    linarith [norm_le_norm_sub_add (proxOp μ (realToEReal g) (w ω).snd) y₀,
      joint_snd_norm_le (w ω)]
  simp only [Pi.add_apply]; exact hbd

/-- Measurability and `L²` integrability propagation along any `mosspJointStep` trajectory. -/
theorem measurable_wSeq_and_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {μ : ℕ → ℝ} (hμ : ∀ k, 0 < μ k) (β : ℝ) (w₀ : JointSpace n)
    {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw0 : ∀ ω, wSeq 0 ω = w₀)
    (hwSucc : ∀ k ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hG_meas : ∀ k, Measurable (GSeq k)) (hG_mem : ∀ k, MemLp (GSeq k) 2 P) :
    ∀ k, Measurable (wSeq k) ∧ MemLp (wSeq k) 2 P := fun k ↦ by
  induction k with
  | zero =>
      rw [show wSeq 0 = fun _ ↦ w₀ from funext hw0]
      exact ⟨measurable_const, memLp_const w₀⟩
  | succ k ih =>
      rcases ih with ⟨hw_meas, hw_mem⟩
      have hm : Measurable (wSeq (k + 1)) := by
        rw [show wSeq (k + 1) = fun ω ↦ mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω) from
          funext (hwSucc k)]
        exact (continuous_mosspJointStep hAss (hμ k) β).measurable.comp
          (hw_meas.prodMk (hG_meas k))
      let x₀' := proxOp (μ k) h 0; let y₀' := proxOp (μ k) (realToEReal g) 0
      let C₀ : ℝ := (1 + |β|) * ‖x₀'‖ + |β| * ‖y₀'‖
      let C₁ : ℝ := 1 + 2 * |β| + 1; let C₂ : ℝ := (1 + |β|) * μ k
      have hmem : MemLp (fun ω ↦ C₀ + C₁ * ‖wSeq k ω‖ + C₂ * ‖GSeq k ω‖) 2 P :=
        ((memLp_const C₀).add (hw_mem.norm.const_mul C₁)).add ((hG_mem k).norm.const_mul C₂)
      refine ⟨hm, hmem.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
      rw [hwSucc k ω]
      set w := wSeq k ω; set G_est := GSeq k ω
      set xNext := mosspStepX h (μ k) w.snd G_est; set zNext := mosspStepZ g (μ k) β w.snd xNext
      have hx_lip : ‖xNext - x₀'‖ ≤ ‖w.snd - μ k • G_est‖ := by
        simpa [xNext, x₀', mosspStepX_apply, dist_eq_norm] using
          (lipschitzWith_proxOp_h_of_Ass hAss (hμ k)).dist_le_mul (w.snd - μ k • G_est) 0
      have hx_le : ‖xNext‖ ≤ ‖x₀'‖ + ‖w‖ + μ k * ‖G_est‖ := by
        have htri := (norm_sub_le w.snd (μ k • G_est)).trans
          (add_le_add (joint_snd_norm_le w) (by rw [norm_smul, Real.norm_of_nonneg (hμ k).le]))
        linarith [norm_le_norm_sub_add xNext x₀']
      have hy_lip : ‖proxOp (μ k) (realToEReal g) w.snd - y₀'‖ ≤ ‖w.snd‖ := by
        simpa [y₀', dist_eq_norm] using
          (lipschitzWith_proxOp_g_of_Ass hAss (hμ k)).dist_le_mul w.snd 0
      have hy_le : ‖proxOp (μ k) (realToEReal g) w.snd‖ ≤ ‖y₀'‖ + ‖w‖ := by
        linarith [norm_le_norm_sub_add (proxOp (μ k) (realToEReal g) w.snd) y₀',
          joint_snd_norm_le w]
      have hz_le : ‖zNext‖ ≤ ‖w‖ + |β| * (‖y₀'‖ + ‖w‖ + ‖xNext‖) := by
        dsimp [zNext]; rw [mosspStepZ_apply]
        have h1 := norm_sub_le w.snd (β • (proxOp (μ k) (realToEReal g) w.snd - xNext))
        rw [norm_smul, Real.norm_eq_abs] at h1
        have h2 : ‖proxOp (μ k) (realToEReal g) w.snd - xNext‖ ≤ ‖y₀'‖ + ‖w‖ + ‖xNext‖ := by
          linarith [norm_sub_le (proxOp (μ k) (realToEReal g) w.snd) xNext]
        nlinarith [abs_nonneg β, joint_snd_norm_le w]
      have hw_next_le : ‖mosspJointStep h g (μ k) β w G_est‖ ≤ ‖xNext‖ + ‖zNext‖ := by
        have hsq := WithLp.prod_norm_sq_eq_of_L2 (mosspJointStep h g (μ k) β w G_est)
        rw [mosspJointStep_fst, mosspJointStep_snd] at hsq
        nlinarith [norm_nonneg (mosspJointStep h g (μ k) β w G_est),
          norm_nonneg xNext, norm_nonneg zNext]
      dsimp [C₀, C₁, C₂]; nlinarith [abs_nonneg β, norm_nonneg w, norm_nonneg G_est]

private lemma continuous_grad_quadPenalty
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (ρ : ℝ) :
    Continuous (fun x ↦ ∇ (quadPenalty f c ρ) x) := by
  have hlip : LipschitzWith (Real.toNNReal L_f) (fun x ↦ ∇ f x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal L_f hAss.nonneg_Lf, dist_eq_norm, dist_eq_norm]
      exact hAss.lip_grad_f x y
  rw [show (fun x ↦ ∇ (quadPenalty f c ρ) x) = fun x ↦ ∇ f x + ρ • constraintAdjoint c x (c x)
    from funext (gradient_quadPenalty hAss.diff_f hAss.diff_c ρ)]
  exact hlip.continuous.add ((continuous_constraintAdjoint_self hAss).const_smul ρ)

private lemma memLp_grad_quadPenalty_of_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {x : Ω → PrimalSpace n} (hx : Measurable x) :
    Measurable (fun ω ↦ ∇ (quadPenalty f c ρ) (x ω)) ∧
      MemLp (fun ω ↦ ∇ (quadPenalty f c ρ) (x ω)) 2 P := by
  have hm : Measurable (fun ω ↦ ∇ (quadPenalty f c ρ) (x ω)) :=
    (continuous_grad_quadPenalty hAss ρ).measurable.comp hx
  exact ⟨hm, MemLp.of_bound hm.aestronglyMeasurable (G + ρ * (G * C))
    (Filter.Eventually.of_forall fun ω ↦ norm_grad_quadPenalty_le hAss hρ (x ω))⟩

/-- Integrability of the squared penalty-gradient error `‖GSeq k - ∇Q_{ρ_k}(x^k)‖²`. -/
theorem integrable_norm_grad_error_sq_of_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {ρ : ℕ → ℝ} {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n} {k : ℕ}
    (hρ : 0 ≤ ρ k) (hw_meas : Measurable (wSeq k))
    (hG_meas : Measurable (GSeq k)) (hG_mem : MemLp (GSeq k) 2 P) :
    Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P := by
  have hofLp := WithLp.prod_continuous_ofLp 2 (PrimalSpace n) (PrimalSpace n)
  have hfst_meas : Measurable (fun ω ↦ (wSeq k ω).fst) :=
    (continuous_fst.comp hofLp).measurable.comp hw_meas
  obtain ⟨hgrad_meas, hgrad_mem⟩ := memLp_grad_quadPenalty_of_step P hAss hρ hfst_meas
  exact (memLp_two_iff_integrable_sq_norm
    (hG_meas.sub hgrad_meas).aestronglyMeasurable).mp (hG_mem.sub hgrad_mem)

private lemma measurable_potentialVal
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Measurable (potentialVal f c h g ρ μ) := by
  have h_ofLp := WithLp.prod_continuous_ofLp 2 (PrimalSpace n) (PrimalSpace n)
  have hfst := continuous_fst.comp h_ofLp; have hsnd := continuous_snd.comp h_ofLp
  have hQ_cont : Continuous (quadPenalty f c ρ) :=
    (differentiable_quadPenalty hAss.diff_f hAss.diff_c ρ).continuous
  have hm_cont : Continuous (moreauEnv μ (realToEReal g)) :=
    (contDiff_one_moreauEnv_of_convex (realToEReal_isProper' g) (realToEReal_lsc' hAss.convex_g)
      (realToEReal_convex_epigraph' hAss.convex_g) hμ).continuous
  rw [show potentialVal f c h g ρ μ = fun w ↦ quadPenalty f c ρ w.fst + (h w.fst).toReal +
    ‖w.fst - w.snd‖ ^ 2 / (2 * μ) - moreauEnv μ (realToEReal g) w.snd from
    funext (potentialVal_def f c h g ρ μ)]
  exact (((hQ_cont.comp hfst).measurable.add
    (Measurable.ereal_toReal (hAss.lsc_h.measurable.comp hfst.measurable))).add
    ((((hfst.sub hsnd).norm.pow 2).div_const (2 * μ)).measurable)).sub
    (hm_cont.comp hsnd).measurable

/-- Integrability of `ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)` along a measurable `L²`
trajectory starting in `dom h`. -/
theorem integrable_potentialVal_of_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ₀ β : ℝ} {ρ μ : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (w₀ : JointSpace n)
    (hw₀_dom : h w₀.fst ≠ ⊤) {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw0 : ∀ ω, wSeq 0 ω = w₀)
    (hwSucc : ∀ k ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hG_meas : ∀ k, Measurable (GSeq k)) (hG_mem : ∀ k, MemLp (GSeq k) 2 P) :
    ∀ k, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P := by
  have hw_all := measurable_wSeq_and_memLp hAss hb.pos_mu β w₀ hw0 hwSucc hG_meas hG_mem
  have hdom_all := apply_wSeq_fst_ne_top hAss.proper_h hAss.lsc_h hAss.convex_h hb.pos_mu
    (fun ω ↦ by rw [hw0 ω]; exact hw₀_dom) hwSucc
  have hanti_mu : ∀ k, μ k ≤ μ 0 := fun k ↦ antitone_nat_of_succ_le hb.anti_mu (Nat.zero_le k)
  intro k
  induction k with
  | zero =>
      rw [show (fun ω ↦ potentialVal f c h g (ρ 0) (μ 0) (wSeq 0 ω)) =
        fun _ ↦ potentialVal f c h g (ρ 0) (μ 0) w₀ from funext fun ω ↦ by rw [hw0 ω]]
      exact integrable_const _
  | succ k ih =>
      let Φ : Ω → ℝ := fun ω ↦ potentialVal f c h g (ρ (k + 1)) (μ (k + 1)) (wSeq (k + 1) ω)
      let U : Ω → ℝ := fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω) +
        (ρ (k + 1) - ρ k) / 2 * C ^ 2 + smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) +
        μ k * ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2
      have hU_int : Integrable U P :=
        ((ih.add (integrable_const _)).add
          (integrable_smoothingDrift_of_step C (hw_all (k + 1)).1 (hw_all (k + 1)).2)).add
          ((integrable_norm_grad_error_sq_of_step hAss (P := P)
            (hb.pos_rho0.trans_le (hb.rho0_le k)).le (hw_all k).1 (hG_meas k)
            (hG_mem k)).const_mul (μ k))
      let L_bd : ℝ := potentialLowerBound f h g G (μ 0)
      refine ((integrable_const |L_bd|).add hU_int.abs).mono'
        ((measurable_potentialVal hAss (ρ (k + 1)) (hb.pos_mu (k + 1))).comp
          (hw_all (k + 1)).1).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hlo : L_bd ≤ Φ ω := potentialVal_ge_potentialLowerBound hAss
        (hb.pos_rho0.trans_le (hb.rho0_le (k + 1))).le (hb.pos_mu (k + 1))
        (hanti_mu (k + 1)) (hdom_all (k + 1) ω)
      have hdesc := potentialVal_descent_step hAss (hdom_all k ω) hb.pos_rho0 (hb.rho0_le k)
        (hb.mono_rho k) (hb.pos_mu (k + 1)) (hb.anti_mu k)
        hb.pos_beta hb.beta_le_one (GSeq k ω)
      have hdrop : 0 ≤ (((2 * μ k)⁻¹ - penaltySmoothConst (ρ k) ρ₀ L_f G C L_c) / 2) *
          ‖mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω) - wSeq k ω‖ ^ 2 :=
        mul_nonneg (by linarith [smooth_le_inv_two_mul (hb.pos_mu k) (hb.mu_mul_smooth_le k)])
          (sq_nonneg _)
      have hhi : Φ ω ≤ U ω := by dsimp [Φ, U]; rw [hwSucc k ω]; linarith
      have habs : |Φ ω| ≤ |L_bd| + |U ω| := abs_le.mpr
        ⟨by linarith [neg_abs_le L_bd, abs_nonneg (U ω)],
          by linarith [le_abs_self (U ω), abs_nonneg L_bd]⟩
      rw [Pi.add_apply, Real.norm_eq_abs]; exact habs

/-- Integrability of `ω ↦ ‖mosspUnifiedResidual ...‖²` at step `k`. -/
theorem integrable_norm_unifiedResidual_sq_of_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {ρ μ : ℕ → ℝ} {k : ℕ} (hρ : 0 ≤ ρ k) (hμ : 0 < μ k)
    {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw_meas : Measurable (wSeq k)) (hw_mem : MemLp (wSeq k) 2 P)
    (hw1_meas : Measurable (wSeq (k + 1))) (hw1_mem : MemLp (wSeq (k + 1)) 2 P)
    (hG_meas : Measurable (GSeq k)) (hG_mem : MemLp (GSeq k) 2 P) :
    Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2) P := by
  obtain ⟨hprox_meas, hprox_mem⟩ := memLp_prox_g_of_step hAss hμ hw_meas hw_mem
  obtain ⟨hx1_meas, hx1_mem⟩ := memLp_fst_of_memLp hw1_meas hw1_mem
  obtain ⟨hgrad_meas, hgrad_mem⟩ := memLp_grad_quadPenalty_of_step P hAss hρ hx1_meas
  have hu_mem := (hgrad_mem.sub hG_mem).add ((hprox_mem.sub hx1_mem).const_smul (μ k)⁻¹)
  have hu_meas := (hgrad_meas.sub hG_meas).add ((hprox_meas.sub hx1_meas).const_smul (μ k)⁻¹)
  exact ((memLp_two_iff_integrable_sq_norm hu_meas.aestronglyMeasurable).mp hu_mem).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [mosspUnifiedResidual_def]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply])

/-- Integrability of `ω ↦ ‖x^{k+1}(ω) - prox_{μ_k g}(z^k(ω))‖²`. -/
theorem integrable_norm_prox_diff_sq_of_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {μ : ℕ → ℝ} {k : ℕ} (hμ : 0 < μ k) {wSeq : ℕ → Ω → JointSpace n}
    (hw_meas : Measurable (wSeq k)) (hw_mem : MemLp (wSeq k) 2 P)
    (hw1_meas : Measurable (wSeq (k + 1))) (hw1_mem : MemLp (wSeq (k + 1)) 2 P) :
    Integrable (fun ω ↦ ‖(wSeq (k + 1) ω).fst -
      proxOp (μ k) (realToEReal g) (wSeq k ω).snd‖ ^ 2) P := by
  obtain ⟨hprox_meas, hprox_mem⟩ := memLp_prox_g_of_step hAss hμ hw_meas hw_mem
  obtain ⟨hx1_meas, hx1_mem⟩ := memLp_fst_of_memLp hw1_meas hw1_mem
  exact (memLp_two_iff_integrable_sq_norm (hx1_meas.sub hprox_meas).aestronglyMeasurable).mp
    (hx1_mem.sub hprox_mem)

/-- Integrability of `ω ↦ ‖c (wSeq (k + 1) ω).fst‖²` from boundedness of `c`. -/
theorem integrable_norm_c_sq_of_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {wSeq : ℕ → Ω → JointSpace n} {k : ℕ} (hw1_meas : Measurable (wSeq (k + 1))) :
    Integrable (fun ω ↦ ‖c (wSeq (k + 1) ω).fst‖ ^ 2) P := by
  have hofLp := WithLp.prod_continuous_ofLp 2 (PrimalSpace n) (PrimalSpace n)
  refine Integrable.of_bound
    (((hAss.diff_c.continuous.comp (continuous_fst.comp hofLp)).norm.pow 2).measurable.comp
      hw1_meas).aestronglyMeasurable (C ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hAss.bound_c _) 2

/-- Integrability of `ω ↦ ‖∇c(x^{k+1}(ω)) c(x^{k+1}(ω))‖²` from boundedness of `∇c` and `c`. -/
theorem integrable_norm_constraintAdjoint_self_sq_of_step {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {wSeq : ℕ → Ω → JointSpace n} {k : ℕ} (hw1_meas : Measurable (wSeq (k + 1))) :
    Integrable (fun ω ↦ ‖constraintAdjoint c (wSeq (k + 1) ω).fst
      (c (wSeq (k + 1) ω).fst)‖ ^ 2) P := by
  have hofLp := WithLp.prod_continuous_ofLp 2 (PrimalSpace n) (PrimalSpace n)
  refine Integrable.of_bound
    ((((continuous_constraintAdjoint_self hAss).comp (continuous_fst.comp hofLp)).norm.pow
      2).measurable.comp hw1_meas).aestronglyMeasurable ((G * C) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_constraintAdjoint_self_le hAss _) 2

end RegularityAndIntegrability

/-! ### 3. Repaired Lemmas C.5 and C.6 & Nonconstant-`μ_k` Counterexample -/

section RepairedC5C6

variable {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
  {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}

omit [IsProbabilityMeasure P] in
private lemma telescope_potential_sum (P : Measure Ω) (f : PrimalSpace n → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ : ℕ → ℝ) (wSeq : ℕ → Ω → JointSpace n) (K : ℕ) :
    ∑ k ∈ Finset.range K,
      (∫ ω, potentialVal f c h g (ρ k) (μ k) (wSeq k ω) ∂P -
        ∫ ω, potentialVal f c h g (ρ (k + 1)) (μ (k + 1)) (wSeq (k + 1) ω) ∂P) =
      ∫ ω, potentialVal f c h g (ρ 0) (μ 0) (wSeq 0 ω) ∂P -
        ∫ ω, potentialVal f c h g (ρ K) (μ K) (wSeq K ω) ∂P := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; ring

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private lemma wSeq_fst_ne_top_le {μ : ℕ → ℝ} {β : ℝ} (hprop : TauCeti.IsProper h)
    (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ (VariationalAnalysis.epigraph h))
    (hμ : ∀ k, 0 < μ k) {K : ℕ} {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω)) :
    ∀ k ≤ K, ∀ ω, h (wSeq k ω).fst ≠ ⊤ := fun k hk ↦ by
  induction k with
  | zero => exact hw₀
  | succ k _ =>
      intro ω; rw [hwSucc k (Nat.lt_of_succ_le hk) ω]
      exact apply_mosspJointStep_fst_ne_top hprop hlsc hconv (hμ k) β (wSeq k ω) (GSeq k ω)

private lemma twelve_coeff_le {v β extra μ_k μ_K M : ℝ}
    (hv₁ : v ≤ 1 / 4) (hextra : 0 ≤ extra) (hμ_k : 0 < μ_k) (hμ_K : 0 < μ_K)
    (hμ_le : μ_K ≤ μ_k) (hM : v ^ 2 + β⁻¹ ^ 2 + extra ≤ M) :
    12 * ((v ^ 2 + β⁻¹ ^ 2 + extra) / (μ_k * (1 - 2 * v))) ≤ 24 * M / μ_K := by
  have hden_pos : 0 < 1 - 2 * v := by linarith
  have h1 : (v ^ 2 + β⁻¹ ^ 2 + extra) / (1 - 2 * v) ≤ 2 * M := by
    rw [div_le_iff₀ hden_pos]; nlinarith
  have h2 : (v ^ 2 + β⁻¹ ^ 2 + extra) / (μ_k * (1 - 2 * v)) =
      μ_k⁻¹ * ((v ^ 2 + β⁻¹ ^ 2 + extra) / (1 - 2 * v)) := by field_simp
  rw [h2]
  have h3 := mul_le_mul ((inv_le_inv₀ hμ_k hμ_K).mpr hμ_le) h1
    (div_nonneg (by positivity) hden_pos.le) (inv_nonneg.mpr hμ_K.le)
  have h4 : 12 * (μ_K⁻¹ * (2 * M)) = 24 * M / μ_K := by ring
  linarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 12)]

private lemma avg_expected_weighted_core {L_f L_c C G ρ₀ β M : ℝ} {ρ μ : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) {K : ℕ} (hK : 0 < K)
    {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hIntPot : ∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P)
    (hIntDrift : ∀ k < K,
      Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) P)
    (hIntE : ∀ k < K,
      Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P)
    {qSeq : ℕ → Ω → ℝ} (hIntQ : ∀ k < K, Integrable (qSeq k) P)
    {cSeq : ℕ → ℝ} (hc_le : ∀ k < K, cSeq k ≤ 24 * M / μ K) (hM_nn : 0 ≤ M)
    (hpt : ∀ k < K, ∀ ω, qSeq k ω ≤
      3 * ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 + cSeq k *
        (potentialVal f c h g (ρ k) (μ k) (wSeq k ω) -
          potentialVal f c h g (ρ (k + 1)) (μ (k + 1)) (wSeq (k + 1) ω) +
          smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) +
          (ρ (k + 1) - ρ k) / 2 * C ^ 2 +
          μ k * ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2)) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, qSeq k ω ∂P ≤
      24 * M / (μ K * K) *
        (∫ ω, potentialVal f c h g (ρ 0) (μ 0) (wSeq 0 ω) ∂P -
          potentialLowerBound f h g G (μ 0)) +
      24 * M / (μ K * K) * ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
        ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P) +
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (3 + 24 * M * (μ k / μ K)) *
        ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := by
  have hdom := wSeq_fst_ne_top_le hAss.proper_h hAss.lsc_h hAss.convex_h hb.pos_mu hw₀ hwSucc
  have hstep : ∀ k ∈ Finset.range K, ∫ ω, qSeq k ω ∂P ≤
      24 * M / μ K * ((∫ ω, potentialVal f c h g (ρ k) (μ k) (wSeq k ω) ∂P -
          ∫ ω, potentialVal f c h g (ρ (k + 1)) (μ (k + 1)) (wSeq (k + 1) ω) ∂P) +
        ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
          ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P)) +
      (3 + 24 * M * (μ k / μ K)) *
        ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := fun k hk ↦ by
    have hk_lt := Finset.mem_range.mp hk
    let P_k := fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)
    let P_next := fun ω ↦ potentialVal f c h g (ρ (k + 1)) (μ (k + 1)) (wSeq (k + 1) ω)
    let D_k := fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)
    let E_k := fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2
    let d_k := (ρ (k + 1) - ρ k) / 2 * C ^ 2; let c₀ := 24 * M / μ K
    have h1 : Integrable (fun ω ↦ P_k ω - P_next ω) P :=
      (hIntPot k hk_lt.le).sub (hIntPot (k + 1) hk_lt)
    have h2 : Integrable (fun ω ↦ P_k ω - P_next ω + D_k ω) P := h1.add (hIntDrift k hk_lt)
    have h3 : Integrable (fun ω ↦ P_k ω - P_next ω + D_k ω + d_k) P :=
      h2.add (integrable_const d_k)
    have h4 : Integrable (fun ω ↦ c₀ * (P_k ω - P_next ω + D_k ω + d_k)) P := h3.const_mul c₀
    have h5 : Integrable (fun ω ↦ (3 + c₀ * μ k) * E_k ω) P := (hIntE k hk_lt).const_mul _
    have hpt_k : ∀ ω, qSeq k ω ≤ c₀ * (P_k ω - P_next ω + D_k ω + d_k) +
        (3 + c₀ * μ k) * E_k ω := fun ω ↦ by
      have hdesc := potentialVal_descent_step hAss (hdom k hk_lt.le ω) hb.pos_rho0 (hb.rho0_le k)
        (hb.mono_rho k) (hb.pos_mu (k + 1)) (hb.anti_mu k) hb.pos_beta hb.beta_le_one (GSeq k ω)
      have hdrop : 0 ≤ (((2 * μ k)⁻¹ - penaltySmoothConst (ρ k) ρ₀ L_f G C L_c) / 2) *
          ‖mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω) - wSeq k ω‖ ^ 2 :=
        mul_nonneg (by linarith [smooth_le_inv_two_mul (hb.pos_mu k) (hb.mu_mul_smooth_le k)])
          (sq_nonneg _)
      have hgap_nn : 0 ≤ P_k ω - P_next ω + D_k ω + d_k + μ k * E_k ω := by
        dsimp [P_k, P_next, D_k, d_k, E_k]; rw [hwSucc k hk_lt ω]; linarith
      have hmul := mul_le_mul_of_nonneg_right (hc_le k hk_lt) hgap_nn
      dsimp [c₀, P_k, P_next, D_k, d_k, E_k] at hmul ⊢; linarith [hpt k hk_lt ω]
    have hint := integral_mono (hIntQ k hk_lt) (h4.add h5) hpt_k
    have hμK_ne : μ K ≠ 0 := (hb.pos_mu K).ne'
    have hfac : c₀ * μ k = 24 * M * (μ k / μ K) := by dsimp [c₀]; field_simp
    simp only [Pi.add_apply] at hint
    rw [integral_add h4 h5, integral_const_mul, integral_const_mul,
      integral_add h2 (integrable_const d_k), integral_add h1 (hIntDrift k hk_lt),
      integral_sub (hIntPot k hk_lt.le) (hIntPot (k + 1) hk_lt), integral_const] at hint
    simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one] at hint
    refine hint.trans_eq ?_; dsimp [c₀, P_k, P_next, D_k, d_k, E_k] at hfac ⊢; rw [hfac]; ring
  have htele := telescope_potential_sum P f c h g ρ μ wSeq K
  have hlow_int : potentialLowerBound f h g G (μ 0) ≤
      ∫ ω, potentialVal f c h g (ρ K) (μ K) (wSeq K ω) ∂P := by
    simpa using integral_mono (integrable_const (potentialLowerBound f h g G (μ 0)))
      (hIntPot K le_rfl) fun ω ↦ potentialVal_ge_potentialLowerBound hAss
        (hb.pos_rho0.trans_le (hb.rho0_le K)).le (hb.pos_mu K)
        (antitone_nat_of_succ_le hb.anti_mu (Nat.zero_le K)) (hdom K le_rfl ω)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hc₀_nn : 0 ≤ 24 * M / μ K := div_nonneg (mul_nonneg (by norm_num) hM_nn) (hb.pos_mu K).le
  have hsum_split : ∑ k ∈ Finset.range K,
      (24 * M / μ K * ((∫ ω, potentialVal f c h g (ρ k) (μ k) (wSeq k ω) ∂P -
          ∫ ω, potentialVal f c h g (ρ (k + 1)) (μ (k + 1)) (wSeq (k + 1) ω) ∂P) +
        ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
          ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P)) +
      (3 + 24 * M * (μ k / μ K)) *
        ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P) ≤
      24 * M / μ K * (∫ ω, potentialVal f c h g (ρ 0) (μ 0) (wSeq 0 ω) ∂P -
        potentialLowerBound f h g G (μ 0)) +
      24 * M / μ K * ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
        ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P) +
      ∑ k ∈ Finset.range K, (3 + 24 * M * (μ k / μ K)) *
        ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := by
    rw [Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, htele]
    nlinarith [mul_le_mul_of_nonneg_left hlow_int hc₀_nn]
  have havg := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hstep).trans hsum_split)
    (inv_nonneg.mpr hK_pos.le)
  refine havg.trans_eq ?_
  have hdiv : (K : ℝ)⁻¹ * (24 * M / μ K) = 24 * M / (μ K * K) := by field_simp
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hdiv]

omit [IsProbabilityMeasure P] in
private lemma integrable_drift_zero_of_const_mu (P : Measure Ω) (ρ μ : ℕ → ℝ) (C : ℝ)
    {μConst : ℝ} (hμ_const : ∀ k, μ k = μConst) (wSeq : ℕ → Ω → JointSpace n) (K : ℕ) :
    (∀ k < K, Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) P) ∧
      ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
        ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P) =
        ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2) := by
  have hzero : ∀ k (ω : Ω), smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) = 0 :=
    fun k ω ↦ by rw [hμ_const k, hμ_const (k + 1), smoothingDrift_self]
  refine ⟨fun k _ ↦ ?_, Finset.sum_congr rfl fun k _ ↦ by simp [hzero k]⟩
  rw [show (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) = fun _ ↦ (0 : ℝ)
    from funext (hzero k)]
  exact integrable_zero _ _ P

omit [IsProbabilityMeasure P] in
private lemma const_mu_sum_factor {μ : ℕ → ℝ} {μConst : ℝ} (hμ_const : ∀ k, μ k = μConst)
    (hμ_pos : 0 < μConst) (K : ℕ) (a b : ℝ) (E : ℕ → ℝ) (invDenom : ℝ) :
    invDenom * ∑ k ∈ Finset.range K, (a + b * (μ k / μ K)) * E k =
      (a + b) * invDenom * ∑ k ∈ Finset.range K, E k := by
  have hcongr : ∑ k ∈ Finset.range K, (a + b * (μ k / μ K)) * E k =
      ∑ k ∈ Finset.range K, (a + b) * E k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hμ_const k, hμ_const K, div_self hμ_pos.ne', mul_one]
  rw [hcongr, ← Finset.mul_sum]; ring

omit [IsProbabilityMeasure P] in
private lemma weighted_penalty_master {cval P0 Dsum μK r G lhs : ℝ} {K : ℕ} {μ E U : ℕ → ℝ}
    (hK : 0 < K) (hr_pos : 0 < r) (hμK_pos : 0 < μK)
    (hu : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, U k ≤
      24 * cval / (μK * K) * P0 + 24 * cval / (μK * K) * Dsum +
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (3 + 24 * cval * (μ k / μK)) * E k)
    (h_base : lhs ≤ 2 / (r * K) * ∑ k ∈ Finset.range K, U k + 18 * G ^ 2 / r) :
    lhs ≤ 48 * cval / (r * μK * K) * (P0 + Dsum) + 18 * G ^ 2 / r +
      (r * K)⁻¹ * ∑ k ∈ Finset.range K, (6 + 48 * cval * (μ k / μK)) * E k := by
  have hr_ne := hr_pos.ne'
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have hμK_ne := hμK_pos.ne'
  have hfac : 2 / (r * K) * ∑ k ∈ Finset.range K, U k =
      2 / r * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, U k) := by field_simp
  rw [hfac] at h_base
  have hmul := mul_le_mul_of_nonneg_left hu (div_nonneg zero_le_two hr_pos.le)
  refine (h_base.trans (add_le_add hmul le_rfl)).trans_eq ?_
  have hsum_e : 2 / r * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (3 + 24 * cval * (μ k / μK)) * E k) =
      (r * K)⁻¹ * ∑ k ∈ Finset.range K, (6 + 48 * cval * (μ k / μK)) * E k := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp; ring
  have h12 : 2 / r * (24 * cval / (μK * K) * P0 + 24 * cval / (μK * K) * Dsum) =
      48 * cval / (r * μK * K) * (P0 + Dsum) := by field_simp; ring
  rw [mul_add, h12, mul_add, hsum_e]; ring

omit [IsProbabilityMeasure P] in
private lemma unifiedResidual_kkt_of_traj {L_f L_c C G : ℝ} {ρ μ : ℕ → ℝ} {β : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hμ : ∀ k, 0 < μ k)
    {K : ℕ} {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω)) :
    ∀ k < K, ∀ᵐ ω ∂P, InKKTInclusionAt f c h g (wSeq (k + 1) ω).fst
      (proxOp (μ k) (realToEReal g) (wSeq k ω).snd) (mosspUnifiedResidual f c g (ρ k) (μ k)
        (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)) (ρ k • c (wSeq (k + 1) ω).fst) :=
  fun k hk ↦ Filter.Eventually.of_forall fun ω ↦ by
    rw [show (wSeq (k + 1) ω).fst = mosspStepX h (μ k) (wSeq k ω).snd (GSeq k ω) by
      rw [hwSucc k hk ω, mosspJointStep_fst]]
    exact unifiedResidual_inKKTInclusionAt hAss.proper_h hAss.lsc_h hAss.convex_h
      hAss.convex_g hAss.diff_f hAss.diff_c (hμ k) (wSeq k ω).snd (GSeq k ω)

omit [IsProbabilityMeasure P] in
private lemma minPenalty_pos_of_bounds {L_f G C L_c ρ₀ β : ℝ} {ρ μ : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) {K : ℕ} (hK : 0 < K) :
    0 < minPenalty ρ K := by
  simp only [minPenalty_def, hK, ↓reduceDIte]
  obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr hK.ne') ρ
  exact hk₀_eq ▸ hb.pos_rho0.trans_le (hb.rho0_le k₀)

/-- **Repaired Lemma C.5** (general weighted-error form): for any `HasMonotoneStepBounds`
schedule and unified trajectory `(wSeq, GSeq)` starting in `dom h`, the expected average residual
satisfies the sharp bound with `μ_k / μ_K` weights on `𝔼[‖e^k‖²]`. -/
theorem avg_expected_norm_u_sq_le_weighted {L_f L_c C G ρ₀ β : ℝ} {ρ μ : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) {K : ℕ} (hK : 0 < K)
    {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hIntPot : ∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P)
    (hIntDrift : ∀ k < K,
      Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) P)
    (hIntE : ∀ k < K,
      Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2) P) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖mosspUnifiedResidual f c g (ρ k) (μ k)
        (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2 ∂P ≤
      24 * (1 / 16 + β⁻¹ ^ 2) / (μ K * K) *
        (∫ ω, potentialVal f c h g (ρ 0) (μ 0) (wSeq 0 ω) ∂P -
          potentialLowerBound f h g G (μ 0)) +
      24 * (1 / 16 + β⁻¹ ^ 2) / (μ K * K) * ∑ k ∈ Finset.range K,
        ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
          ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P) +
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (3 + 24 * (1 / 16 + β⁻¹ ^ 2) * (μ k / μ K)) *
        ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := by
  have hdom := wSeq_fst_ne_top_le hAss.proper_h hAss.lsc_h hAss.convex_h hb.pos_mu hw₀ hwSucc
  let cSeq : ℕ → ℝ := fun k ↦
    12 * (((μ k * penaltySmoothConst (ρ k) ρ₀ L_f G C L_c) ^ 2 + β⁻¹ ^ 2 + 0) /
      (μ k * (1 - 2 * (μ k * penaltySmoothConst (ρ k) ρ₀ L_f G C L_c))))
  refine avg_expected_weighted_core hAss hb hK hw₀ hwSucc hIntPot hIntDrift hIntE hIntU
    (M := 1 / 16 + β⁻¹ ^ 2) (cSeq := cSeq) (fun k hk ↦ ?_) (by positivity) (fun k hk ω ↦ ?_)
  · set L_k := penaltySmoothConst (ρ k) ρ₀ L_f G C L_c
    have hv₀ : 0 ≤ μ k * L_k := mul_nonneg (hb.pos_mu k).le
      (hasLipschitzGrad_quadPenalty hAss hb.pos_rho0 (hb.rho0_le k)).nonneg
    exact twelve_coeff_le (hb.mu_mul_smooth_le k) le_rfl (hb.pos_mu k) (hb.pos_mu K)
      (antitone_nat_of_succ_le hb.anti_mu hk.le) (by nlinarith [hb.mu_mul_smooth_le k])
  · have hu := norm_unifiedResidual_sq_le (μ_k := μ k) hAss hb.pos_rho0 (hb.rho0_le k)
      hb.pos_beta.ne' (wSeq k ω) (GSeq k ω)
    have hstep := norm_jointStep_sub_sq_le hAss (hdom k hk.le ω) hb.pos_rho0 (hb.rho0_le k)
      (hb.mono_rho k) (hb.pos_mu (k + 1)) (hb.anti_mu k) (hb.mu_mul_smooth_le k)
      hb.pos_beta hb.beta_le_one (GSeq k ω)
    rw [← hwSucc k hk ω] at hu hstep
    set L_k := penaltySmoothConst (ρ k) ρ₀ L_f G C L_c
    have hden_ne : 1 - 2 * (μ k * L_k) ≠ 0 := by linarith [hb.mu_mul_smooth_le k]
    have hμ_ne := (hb.pos_mu k).ne'; have hβ_ne := hb.pos_beta.ne'
    have hfac_eq : 3 * (L_k ^ 2 + (μ k * β)⁻¹ ^ 2) * (4 * μ k / (1 - 2 * μ k * L_k)) = cSeq k :=
      by dsimp [cSeq]; field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left hstep
      (by positivity : 0 ≤ 3 * (L_k ^ 2 + (μ k * β)⁻¹ ^ 2))
    rw [← mul_assoc, hfac_eq] at hmul; linarith

/-- **Repaired Lemma C.5** (constant-`μ` exact form): when `∀ k, μ k = μConst`, the exact paper
inequality holds with `Δ_{k+1} = 0` and unweighted `‖e^k‖²` sum. -/
theorem avg_expected_norm_u_sq_le_const_mu {L_f L_c C G ρ₀ β μConst : ℝ} {ρ μ : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (hμ_const : ∀ k, μ k = μConst)
    {K : ℕ} (hK : 0 < K) {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hIntPot : ∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P)
    (hIntE : ∀ k < K,
      Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2) P) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖mosspUnifiedResidual f c g (ρ k) (μ k)
        (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2 ∂P ≤
      24 * (1 / 16 + β⁻¹ ^ 2) / (μConst * K) *
        (∫ ω, potentialVal f c h g (ρ 0) μConst (wSeq 0 ω) ∂P -
          potentialLowerBound f h g G μConst) +
      (3 + 24 * (1 / 16 + β⁻¹ ^ 2)) / K * ∑ k ∈ Finset.range K,
        ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P +
      24 * (1 / 16 + β⁻¹ ^ 2) / (μConst * K) *
        ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2) := by
  obtain ⟨hIntDrift, hdrift0⟩ := integrable_drift_zero_of_const_mu P ρ μ C hμ_const wSeq K
  have hw :=
    avg_expected_norm_u_sq_le_weighted hAss hb hK hw₀ hwSucc hIntPot hIntDrift hIntE hIntU
  rw [const_mu_sum_factor hμ_const (hμ_const 0 ▸ hb.pos_mu 0) K 3 (24 * (1 / 16 + β⁻¹ ^ 2))
      (fun k ↦ ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P) (K : ℝ)⁻¹,
    hμ_const K, hμ_const 0, hdrift0,
    show (3 + 24 * (1 / 16 + β⁻¹ ^ 2)) * (K : ℝ)⁻¹ = (3 + 24 * (1 / 16 + β⁻¹ ^ 2)) / K by ring]
    at hw
  linarith

/-- **Repaired Lemma C.6** (`\label{Eq: the criticality measure error bound in expectation}`,
weighted-error average form). -/
theorem avg_max_expected_norm_residual_sq_le_weighted {L_f L_c C G ρ₀ β : ℝ} {ρ μ : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) {K : ℕ} (hK : 0 < K)
    {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hIntPot : ∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P)
    (hIntDrift : ∀ k < K,
      Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) P)
    (hIntE : ∀ k < K,
      Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2) P)
    (hIntProx : ∀ k < K, Integrable (fun ω ↦ ‖(wSeq (k + 1) ω).fst -
      proxOp (μ k) (realToEReal g) (wSeq k ω).snd‖ ^ 2) P) :
    max ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖mosspUnifiedResidual f c g (ρ k) (μ k)
          (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2 ∂P)
        ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖(wSeq (k + 1) ω).fst -
          proxOp (μ k) (realToEReal g) (wSeq k ω).snd‖ ^ 2 ∂P) ≤
      24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ 0 / β) ^ 2) / (μ K * K) *
        (∫ ω, potentialVal f c h g (ρ 0) (μ 0) (wSeq 0 ω) ∂P -
          potentialLowerBound f h g G (μ 0)) +
      24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ 0 / β) ^ 2) / (μ K * K) * ∑ k ∈ Finset.range K,
        ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
          ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P) +
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (3 + 24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ 0 / β) ^ 2) * (μ k / μ K)) *
          ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := by
  have hdom := wSeq_fst_ne_top_le hAss.proper_h hAss.lsc_h hAss.convex_h hb.pos_mu hw₀ hwSucc
  let M := 1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ 0 / β) ^ 2
  let cSeq : ℕ → ℝ := fun k ↦
    12 * (((μ k * penaltySmoothConst (ρ k) ρ₀ L_f G C L_c) ^ 2 + β⁻¹ ^ 2 +
      1 / 3 * (μ k / β) ^ 2) / (μ k * (1 - 2 * (μ k * penaltySmoothConst (ρ k) ρ₀ L_f G C L_c))))
  have hc_le : ∀ k < K, cSeq k ≤ 24 * M / μ K := fun k hk ↦ by
    set L_k := penaltySmoothConst (ρ k) ρ₀ L_f G C L_c
    have hv₀ : 0 ≤ μ k * L_k := mul_nonneg (hb.pos_mu k).le
      (hasLipschitzGrad_quadPenalty hAss hb.pos_rho0 (hb.rho0_le k)).nonneg
    have hdiv : μ k / β ≤ μ 0 / β :=
      div_le_div_of_nonneg_right (antitone_nat_of_succ_le hb.anti_mu (Nat.zero_le k))
        hb.pos_beta.le
    have hnn : 0 ≤ μ k / β := div_nonneg (hb.pos_mu k).le hb.pos_beta.le
    have hM : (μ k * L_k) ^ 2 + β⁻¹ ^ 2 + 1 / 3 * (μ k / β) ^ 2 ≤ M := by
      dsimp [M]; nlinarith [hb.mu_mul_smooth_le k]
    exact twelve_coeff_le (hb.mu_mul_smooth_le k) (by positivity) (hb.pos_mu k) (hb.pos_mu K)
      (antitone_nat_of_succ_le hb.anti_mu hk.le) hM
  have hmax_pt : ∀ k < K, ∀ ω,
      max (‖mosspUnifiedResidual f c g (ρ k) (μ k)
          (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2)
        (‖(wSeq (k + 1) ω).fst - proxOp (μ k) (realToEReal g) (wSeq k ω).snd‖ ^ 2) ≤
      3 * ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 + cSeq k *
        (potentialVal f c h g (ρ k) (μ k) (wSeq k ω) -
          potentialVal f c h g (ρ (k + 1)) (μ (k + 1)) (wSeq (k + 1) ω) +
          smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) +
          (ρ (k + 1) - ρ k) / 2 * C ^ 2 +
          μ k * ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) := fun k hk ω ↦ by
    have hmx := max_norm_unifiedResidual_sq_le (μ_k := μ k) hAss hb.pos_rho0 (hb.rho0_le k)
      hb.pos_beta.ne' (wSeq k ω) (GSeq k ω)
    have hstep := norm_jointStep_sub_sq_le hAss (hdom k hk.le ω) hb.pos_rho0 (hb.rho0_le k)
      (hb.mono_rho k) (hb.pos_mu (k + 1)) (hb.anti_mu k) (hb.mu_mul_smooth_le k)
      hb.pos_beta hb.beta_le_one (GSeq k ω)
    rw [← hwSucc k hk ω] at hmx hstep
    set L_k := penaltySmoothConst (ρ k) ρ₀ L_f G C L_c
    have hden_ne : 1 - 2 * (μ k * L_k) ≠ 0 := by linarith [hb.mu_mul_smooth_le k]
    have hμ_ne := (hb.pos_mu k).ne'; have hβ_ne := hb.pos_beta.ne'
    have hfac_eq : (3 * (L_k ^ 2 + (μ k * β)⁻¹ ^ 2) + β⁻¹ ^ 2) *
        (4 * μ k / (1 - 2 * μ k * L_k)) = cSeq k := by dsimp [cSeq]; field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left hstep
      (by positivity : 0 ≤ 3 * (L_k ^ 2 + (μ k * β)⁻¹ ^ 2) + β⁻¹ ^ 2)
    rw [← mul_assoc, hfac_eq] at hmul; linarith
  exact max_le
    (avg_expected_weighted_core hAss hb hK hw₀ hwSucc hIntPot hIntDrift hIntE hIntU
      hc_le (by positivity) fun k hk ω ↦ (le_max_left _ _).trans (hmax_pt k hk ω))
    (avg_expected_weighted_core hAss hb hK hw₀ hwSucc hIntPot hIntDrift hIntE hIntProx
      hc_le (by positivity) fun k hk ω ↦ (le_max_right _ _).trans (hmax_pt k hk ω))

/-- **Repaired Lemma C.6** (`\label{Eq: the criticality measure error bound in expectation}`,
weighted-error `randomizedOutputMeasure` form). -/
theorem max_expected_norm_residual_sq_le_weighted {L_f L_c C G ρ₀ β : ℝ} {ρ μ : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) {K : ℕ} (hK : 0 < K)
    {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hIntPot : ∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P)
    (hIntDrift : ∀ k < K,
      Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) P)
    (hIntE : ∀ k < K,
      Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2) P)
    (hIntProx : ∀ k < K, Integrable (fun ω ↦ ‖(wSeq (k + 1) ω).fst -
      proxOp (μ k) (realToEReal g) (wSeq k ω).snd‖ ^ 2) P) :
    max (∫ p, ‖mosspUnifiedResidual f c g (ρ p.2.val) (μ p.2.val)
          (wSeq p.2.val p.1).snd (wSeq (p.2.val + 1) p.1).fst (GSeq p.2.val p.1)‖ ^ 2
          ∂(randomizedOutputMeasure P K))
        (∫ p, ‖(wSeq (p.2.val + 1) p.1).fst -
          proxOp (μ p.2.val) (realToEReal g) (wSeq p.2.val p.1).snd‖ ^ 2
          ∂(randomizedOutputMeasure P K)) ≤
      24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ 0 / β) ^ 2) / (μ K * K) *
        (∫ ω, potentialVal f c h g (ρ 0) (μ 0) (wSeq 0 ω) ∂P -
          potentialLowerBound f h g G (μ 0)) +
      24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ 0 / β) ^ 2) / (μ K * K) * ∑ k ∈ Finset.range K,
        ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
          ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P) +
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (3 + 24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ 0 / β) ^ 2) * (μ k / μ K)) *
          ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := by
  rw [integral_randomizedOutputMeasure hK hIntU, integral_randomizedOutputMeasure hK hIntProx]
  exact avg_max_expected_norm_residual_sq_le_weighted hAss hb hK hw₀ hwSucc hIntPot hIntDrift
    hIntE hIntU hIntProx

/-- **Repaired Lemma C.6** (`\label{Eq: the criticality measure error bound in expectation}`,
constant-`μ` exact form). -/
theorem max_expected_norm_residual_sq_le_const_mu {L_f L_c C G ρ₀ β μConst : ℝ} {ρ μ : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (hμ_const : ∀ k, μ k = μConst)
    {K : ℕ} (hK : 0 < K) {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hIntPot : ∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P)
    (hIntE : ∀ k < K,
      Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2) P)
    (hIntProx : ∀ k < K, Integrable (fun ω ↦ ‖(wSeq (k + 1) ω).fst -
      proxOp (μ k) (realToEReal g) (wSeq k ω).snd‖ ^ 2) P) :
    max (∫ p, ‖mosspUnifiedResidual f c g (ρ p.2.val) (μ p.2.val)
          (wSeq p.2.val p.1).snd (wSeq (p.2.val + 1) p.1).fst (GSeq p.2.val p.1)‖ ^ 2
          ∂(randomizedOutputMeasure P K))
        (∫ p, ‖(wSeq (p.2.val + 1) p.1).fst -
          proxOp (μ p.2.val) (realToEReal g) (wSeq p.2.val p.1).snd‖ ^ 2
          ∂(randomizedOutputMeasure P K)) ≤
      24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μConst / β) ^ 2) / (μConst * K) *
        (∫ ω, potentialVal f c h g (ρ 0) μConst (wSeq 0 ω) ∂P -
          potentialLowerBound f h g G μConst) +
      24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μConst / β) ^ 2) / (μConst * K) *
        ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2) +
      (24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μConst / β) ^ 2) + 3) / K *
        ∑ k ∈ Finset.range K,
          ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := by
  obtain ⟨hIntDrift, hdrift0⟩ := integrable_drift_zero_of_const_mu P ρ μ C hμ_const wSeq K
  have hw := max_expected_norm_residual_sq_le_weighted hAss hb hK hw₀ hwSucc hIntPot hIntDrift
    hIntE hIntU hIntProx
  rw [const_mu_sum_factor hμ_const (hμ_const 0 ▸ hb.pos_mu 0) K 3
      (24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ 0 / β) ^ 2))
      (fun k ↦ ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P) (K : ℝ)⁻¹,
    hμ_const K, hμ_const 0, hdrift0,
    show (3 + 24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μConst / β) ^ 2)) * (K : ℝ)⁻¹ =
      (24 * (1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μConst / β) ^ 2) + 3) / K by ring] at hw
  exact hw

/-- **Repaired Lemma C.6** (`\label{Eq: the infeasible stationarity error bound in expectation}`,
weighted-error `randomizedOutputMeasure` form). -/
theorem expected_norm_constraintAdjoint_self_sq_le_weighted {L_f L_c C G ρ₀ β : ℝ}
    {ρ μ : ℕ → ℝ} (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) {K : ℕ} (hK : 0 < K)
    {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hIntPot : ∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P)
    (hIntDrift : ∀ k < K,
      Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) P)
    (hIntE : ∀ k < K,
      Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2) P)
    (hIntAdj : ∀ k < K, Integrable (fun ω ↦ ‖constraintAdjoint c (wSeq (k + 1) ω).fst
      (c (wSeq (k + 1) ω).fst)‖ ^ 2) P) :
    ∫ p, ‖constraintAdjoint c (wSeq (p.2.val + 1) p.1).fst
        (c (wSeq (p.2.val + 1) p.1).fst)‖ ^ 2 ∂(randomizedOutputMeasure P K) ≤
      48 * (1 / 16 + β⁻¹ ^ 2) / (minPenalty ρ K ^ 2 * μ K * K) *
        ((∫ ω, potentialVal f c h g (ρ 0) (μ 0) (wSeq 0 ω) ∂P -
            potentialLowerBound f h g G (μ 0)) +
          ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
            ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P)) +
      18 * G ^ 2 / minPenalty ρ K ^ 2 + (minPenalty ρ K ^ 2 * K)⁻¹ * ∑ k ∈ Finset.range K,
        (6 + 48 * (1 / 16 + β⁻¹ ^ 2) * (μ k / μ K)) *
          ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := by
  have hadj := avg_expected_norm_constraintAdjoint_self_sq_le P hAss
    (xSeq := fun k ω ↦ (wSeq k ω).fst)
    (ySeq := fun k ω ↦ proxOp (μ k) (realToEReal g) (wSeq k ω).snd)
    (uSeq := fun k ω ↦ mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω))
    hK (fun k _ ↦ hb.pos_rho0.trans_le (hb.rho0_le k)) hIntAdj hIntU
    (unifiedResidual_kkt_of_traj hAss hb.pos_mu hwSucc)
  have hu :=
    avg_expected_norm_u_sq_le_weighted hAss hb hK hw₀ hwSucc hIntPot hIntDrift hIntE hIntU
  rw [integral_randomizedOutputMeasure hK hIntAdj]
  exact weighted_penalty_master hK (sq_pos_of_pos (minPenalty_pos_of_bounds hb hK))
    (hb.pos_mu K) hu hadj

/-- **Repaired Lemma C.6** (`\label{Eq: the infeasible stationarity error bound in expectation}`,
constant-`μ` exact form). -/
theorem expected_norm_constraintAdjoint_self_sq_le_const_mu {L_f L_c C G ρ₀ β μConst : ℝ}
    {ρ μ : ℕ → ℝ} (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (hμ_const : ∀ k, μ k = μConst)
    {K : ℕ} (hK : 0 < K) {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hIntPot : ∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P)
    (hIntE : ∀ k < K,
      Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2) P)
    (hIntAdj : ∀ k < K, Integrable (fun ω ↦ ‖constraintAdjoint c (wSeq (k + 1) ω).fst
      (c (wSeq (k + 1) ω).fst)‖ ^ 2) P) :
    ∫ p, ‖constraintAdjoint c (wSeq (p.2.val + 1) p.1).fst
        (c (wSeq (p.2.val + 1) p.1).fst)‖ ^ 2 ∂(randomizedOutputMeasure P K) ≤
      48 * (1 / 16 + β⁻¹ ^ 2) / (minPenalty ρ K ^ 2 * μConst * K) *
        ((∫ ω, potentialVal f c h g (ρ 0) μConst (wSeq 0 ω) ∂P -
            potentialLowerBound f h g G μConst) +
          ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2)) +
      18 * G ^ 2 / minPenalty ρ K ^ 2 +
      (6 + 48 * (1 / 16 + β⁻¹ ^ 2)) / (minPenalty ρ K ^ 2 * K) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := by
  obtain ⟨hIntDrift, hdrift0⟩ := integrable_drift_zero_of_const_mu P ρ μ C hμ_const wSeq K
  have hw := expected_norm_constraintAdjoint_self_sq_le_weighted hAss hb hK hw₀ hwSucc
    hIntPot hIntDrift hIntE hIntU hIntAdj
  rw [const_mu_sum_factor hμ_const (hμ_const 0 ▸ hb.pos_mu 0) K 6 (48 * (1 / 16 + β⁻¹ ^ 2))
      (fun k ↦ ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P)
      (minPenalty ρ K ^ 2 * K)⁻¹,
    hμ_const K, hμ_const 0, hdrift0,
    show (6 + 48 * (1 / 16 + β⁻¹ ^ 2)) * (minPenalty ρ K ^ 2 * K)⁻¹ =
      (6 + 48 * (1 / 16 + β⁻¹ ^ 2)) / (minPenalty ρ K ^ 2 * K) by ring] at hw
  exact hw

/-- **Repaired Lemma C.6** (`\label{Eq: the constraints violations error bound in expectation}`,
weighted-error `randomizedOutputMeasure` form under `IsNonsingularAlongIterates`). -/
theorem expected_norm_c_sq_le_weighted {L_f L_c C G δ ρ₀ β : ℝ} {ρ μ : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) {K : ℕ} (hK : 0 < K)
    {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hns : IsNonsingularAlongIterates P c (fun k ω ↦ (wSeq k ω).fst) δ)
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hIntPot : ∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P)
    (hIntDrift : ∀ k < K,
      Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) P)
    (hIntE : ∀ k < K,
      Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2) P)
    (hIntAdj : ∀ k < K, Integrable (fun ω ↦ ‖constraintAdjoint c (wSeq (k + 1) ω).fst
      (c (wSeq (k + 1) ω).fst)‖ ^ 2) P)
    (hIntC : ∀ k < K, Integrable (fun ω ↦ ‖c (wSeq (k + 1) ω).fst‖ ^ 2) P) :
    ∫ p, ‖c (wSeq (p.2.val + 1) p.1).fst‖ ^ 2 ∂(randomizedOutputMeasure P K) ≤
      48 * (1 / 16 + β⁻¹ ^ 2) / (δ ^ 2 * minPenalty ρ K ^ 2 * μ K * K) *
        ((∫ ω, potentialVal f c h g (ρ 0) (μ 0) (wSeq 0 ω) ∂P -
            potentialLowerBound f h g G (μ 0)) +
          ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
            ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P)) +
      18 * G ^ 2 / (δ ^ 2 * minPenalty ρ K ^ 2) +
      (δ ^ 2 * minPenalty ρ K ^ 2 * K)⁻¹ * ∑ k ∈ Finset.range K,
        (6 + 48 * (1 / 16 + β⁻¹ ^ 2) * (μ k / μ K)) *
          ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := by
  obtain ⟨hδ, _⟩ := (isNonsingularAlongIterates_def P c (fun k ω ↦ (wSeq k ω).fst) δ).mp hns
  have hc_avg := avg_expected_norm_c_sq_le P hAss
    (xSeq := fun k ω ↦ (wSeq k ω).fst)
    (ySeq := fun k ω ↦ proxOp (μ k) (realToEReal g) (wSeq k ω).snd)
    (uSeq := fun k ω ↦ mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω))
    hK (fun k _ ↦ hb.pos_rho0.trans_le (hb.rho0_le k)) hns hIntC hIntAdj hIntU
    (unifiedResidual_kkt_of_traj hAss hb.pos_mu hwSucc)
  rw [show minPenalty ρ K ^ 2 * δ ^ 2 * K = (δ ^ 2 * minPenalty ρ K ^ 2) * K by ring] at hc_avg
  have hu :=
    avg_expected_norm_u_sq_le_weighted hAss hb hK hw₀ hwSucc hIntPot hIntDrift hIntE hIntU
  rw [integral_randomizedOutputMeasure hK hIntC]
  exact weighted_penalty_master hK
    (mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos (minPenalty_pos_of_bounds hb hK)))
    (hb.pos_mu K) hu hc_avg

/-- **Repaired Lemma C.6** (`\label{Eq: the constraints violations error bound in expectation}`,
constant-`μ` exact form under `IsNonsingularAlongIterates`). -/
theorem expected_norm_c_sq_le_const_mu {L_f L_c C G δ ρ₀ β μConst : ℝ} {ρ μ : ℕ → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (hμ_const : ∀ k, μ k = μConst)
    {K : ℕ} (hK : 0 < K) {wSeq : ℕ → Ω → JointSpace n} {GSeq : ℕ → Ω → PrimalSpace n}
    (hns : IsNonsingularAlongIterates P c (fun k ω ↦ (wSeq k ω).fst) δ)
    (hw₀ : ∀ ω, h (wSeq 0 ω).fst ≠ ⊤)
    (hwSucc : ∀ k < K, ∀ ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω))
    (hIntPot : ∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P)
    (hIntE : ∀ k < K,
      Integrable (fun ω ↦ ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2) P)
    (hIntU : ∀ k < K, Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)‖ ^ 2) P)
    (hIntAdj : ∀ k < K, Integrable (fun ω ↦ ‖constraintAdjoint c (wSeq (k + 1) ω).fst
      (c (wSeq (k + 1) ω).fst)‖ ^ 2) P)
    (hIntC : ∀ k < K, Integrable (fun ω ↦ ‖c (wSeq (k + 1) ω).fst‖ ^ 2) P) :
    ∫ p, ‖c (wSeq (p.2.val + 1) p.1).fst‖ ^ 2 ∂(randomizedOutputMeasure P K) ≤
      48 * (1 / 16 + β⁻¹ ^ 2) / (δ ^ 2 * minPenalty ρ K ^ 2 * μConst * K) *
        ((∫ ω, potentialVal f c h g (ρ 0) μConst (wSeq 0 ω) ∂P -
            potentialLowerBound f h g G μConst) +
          ∑ k ∈ Finset.range K, ((ρ (k + 1) - ρ k) / 2 * C ^ 2)) +
      18 * G ^ 2 / (δ ^ 2 * minPenalty ρ K ^ 2) +
      (6 + 48 * (1 / 16 + β⁻¹ ^ 2)) / (δ ^ 2 * minPenalty ρ K ^ 2 * K) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P := by
  obtain ⟨hIntDrift, hdrift0⟩ := integrable_drift_zero_of_const_mu P ρ μ C hμ_const wSeq K
  have hw := expected_norm_c_sq_le_weighted hAss hb hK hns hw₀ hwSucc
    hIntPot hIntDrift hIntE hIntU hIntAdj hIntC
  rw [const_mu_sum_factor hμ_const (hμ_const 0 ▸ hb.pos_mu 0) K 6 (48 * (1 / 16 + β⁻¹ ^ 2))
      (fun k ↦ ∫ ω, ‖GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst‖ ^ 2 ∂P)
      (δ ^ 2 * minPenalty ρ K ^ 2 * K)⁻¹,
    hμ_const K, hμ_const 0, hdrift0,
    show (6 + 48 * (1 / 16 + β⁻¹ ^ 2)) * (δ ^ 2 * minPenalty ρ K ^ 2 * K)⁻¹ =
      (6 + 48 * (1 / 16 + β⁻¹ ^ 2)) / (δ ^ 2 * minPenalty ρ K ^ 2 * K) by ring] at hw
  exact hw

end RepairedC5C6

/-! ### 4. Nonconstant-`μ_k` Counterexample (`complexity_analysis.tex:436-491`, Lemma C.5) -/

section Counterexample

private def c5ceE0 : PrimalSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
private def c5ceF (x : PrimalSpace 1) : ℝ := Real.sqrt ((x 0) ^ 2 + 1) - 1
private def c5ceD (t : ℝ) : ℝ := t / Real.sqrt (t ^ 2 + 1)

private def c5ceStep (h : PrimalSpace 1 → EReal) (g : PrimalSpace 1 → ℝ) (μ : ℕ → ℝ) (β : ℝ) :
    ℕ → JointSpace 1 × PrimalSpace 1
  | 0 => (0, EuclideanSpace.single (0 : Fin 1) (100 : ℝ))
  | k + 1 =>
      let prev := c5ceStep h g μ β k
      let wNext := mosspJointStep h g (μ k) β prev.1 prev.2
      (wNext, ∇ c5ceF wNext.fst)

private lemma c5ceF_grad_props :
    Differentiable ℝ c5ceF ∧ (∀ x : PrimalSpace 1, ∇ c5ceF x = c5ceD (x 0) • c5ceE0) ∧
      (∀ x y : PrimalSpace 1, ‖∇ c5ceF x - ∇ c5ceF y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x : PrimalSpace 1, ‖∇ c5ceF x‖ ≤ 1) := by
  have he0 : ‖c5ceE0‖ = 1 := by simp [c5ceE0]
  have hnorm_mul : ∀ r : ℝ, ‖r • c5ceE0‖ = |r| := fun r ↦ by
    rw [norm_smul, he0, mul_one, Real.norm_eq_abs]
  have hproj : ∀ x : PrimalSpace 1,
      HasFDerivAt (fun y : PrimalSpace 1 ↦ y 0) (innerSL ℝ c5ceE0) x := fun x ↦ by
    rw [show (fun y : PrimalSpace 1 ↦ y 0) = innerSL ℝ c5ceE0 from
      funext fun y ↦ by simp [c5ceE0, innerSL_apply_apply, EuclideanSpace.inner_single_left]]
    exact (innerSL ℝ c5ceE0).hasFDerivAt
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1) - 1) (c5ceD t) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const 1
      have hsq : 0 < Real.sqrt (t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      refine ((h1.sqrt (by positivity)).sub_const (1 : ℝ)).congr_deriv ?_
      dsimp [c5ceD]; field_simp
  have hgradAt : ∀ x : PrimalSpace 1, HasGradientAt c5ceF (c5ceD (x 0) • c5ceE0) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hφ (x 0)).comp_hasFDerivAt x (hproj x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [c5ceE0, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hgrad : ∀ x : PrimalSpace 1, ∇ c5ceF x = c5ceD (x 0) • c5ceE0 :=
    fun x ↦ (hgradAt x).gradient
  have hderiv : ∀ t : ℝ, HasDerivAt c5ceD (1 / ((t ^ 2 + 1) * Real.sqrt (t ^ 2 + 1))) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const 1
      have h2 := (h1.sqrt (by positivity)).congr_deriv (show 2 * t / (2 * Real.sqrt (t ^ 2 + 1)) =
        t / Real.sqrt (t ^ 2 + 1) by field_simp)
      refine (HasDerivAt.div (hasDerivAt_id t) h2
        (Real.sqrt_pos.mpr (by positivity)).ne').congr_deriv ?_
      have hsq2 : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
      simp only [id_eq]; field_simp; rw [hsq2]; ring
  have hdlip : ∀ a b : ℝ, |c5ceD a - c5ceD b| ≤ 1 * |a - b| := fun a b ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hderiv t).differentiableAt)
      (fun t _ ↦ by
        rw [(hderiv t).deriv, Real.norm_of_nonneg (by positivity), one_div,
          inv_le_one₀ (by positivity)]
        have h1 : 1 ≤ t ^ 2 + 1 := by linarith [sq_nonneg t]
        have h2 : 1 ≤ Real.sqrt (t ^ 2 + 1) := Real.one_le_sqrt.mpr h1
        nlinarith)
      (Set.mem_univ b) (Set.mem_univ a)
  refine ⟨fun x ↦ (hgradAt x).differentiableAt, hgrad, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [hgrad x, hgrad y, ← sub_smul, hnorm_mul]
    have hx : ∀ z : PrimalSpace 1, z = (z 0) • c5ceE0 := fun z ↦ by
      ext i; fin_cases i; simp [c5ceE0]
    have hxy : ‖x - y‖ = |x 0 - y 0| := by conv_lhs => rw [hx x, hx y, ← sub_smul, hnorm_mul]
    exact hxy ▸ hdlip (x 0) (y 0)
  · rw [hgrad x, hnorm_mul]; dsimp [c5ceD]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)

/-- **Nonconstant-`μ_k` counterexample** (`complexity_analysis.tex:436-491`, Lemma C.5):
on a 1D smooth convex unconstrained model with nonincreasing smoothing `μ₀ = 1/8`,
`μ_k = 5 / 10^6` (`k ≥ 1`), all hypotheses of Lemma C.2/C.5 hold while the literal paper bound
without the `μ_k / μ_K` weights fails strictly (`RHS < 0.61 < 0.98 < LHS`). -/
theorem exists_lemmaC5_nonconstant_mu_counterexample :
    ∃ (f : PrimalSpace 1 → ℝ) (c : PrimalSpace 1 → ConstraintSpace 1)
      (h : PrimalSpace 1 → EReal) (g : PrimalSpace 1 → ℝ)
      (L_f L_c C G ρ₀ β : ℝ) (ρ μ : ℕ → ℝ) (K : ℕ)
      (wSeq : ℕ → Unit → JointSpace 1) (GSeq : ℕ → Unit → PrimalSpace 1),
      let P : Measure Unit := Measure.dirac ()
      let eSeq := fun k ω ↦ GSeq k ω - ∇ (quadPenalty f c (ρ k)) (wSeq k ω).fst
      let uSeq := fun k ω ↦ mosspUnifiedResidual f c g (ρ k) (μ k)
        (wSeq k ω).snd (wSeq (k + 1) ω).fst (GSeq k ω)
      HasBoundedSmoothComponents f c h g L_f L_c C G ∧
      HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β ∧ 0 < K ∧
      (∀ ω, h (wSeq 0 ω).fst ≠ ⊤) ∧
      (∀ k ω, wSeq (k + 1) ω = mosspJointStep h g (μ k) β (wSeq k ω) (GSeq k ω)) ∧
      (∀ k ≤ K, Integrable (fun ω ↦ potentialVal f c h g (ρ k) (μ k) (wSeq k ω)) P) ∧
      (∀ k < K, Integrable (fun ω ↦ smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω)) P) ∧
      (∀ k < K, Integrable (fun ω ↦ ‖eSeq k ω‖ ^ 2) P) ∧
      (∀ k < K, Integrable (fun ω ↦ ‖uSeq k ω‖ ^ 2) P) ∧
      24 * (1 / 16 + β⁻¹ ^ 2) / (μ K * K) *
          (∫ ω, potentialVal f c h g (ρ 0) (μ 0) (wSeq 0 ω) ∂P -
            potentialLowerBound f h g G (μ 0)) +
        (3 + 24 * (1 / 16 + β⁻¹ ^ 2)) / K *
          ∑ k ∈ Finset.range K, ∫ ω, ‖eSeq k ω‖ ^ 2 ∂P +
        24 * (1 / 16 + β⁻¹ ^ 2) / (μ K * K) * ∑ k ∈ Finset.range K,
          ((ρ (k + 1) - ρ k) / 2 * C ^ 2 +
            ∫ ω, smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ω) ∂P) <
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖uSeq k ω‖ ^ 2 ∂P := by
  let c : PrimalSpace 1 → ConstraintSpace 1 := fun _ ↦ 0
  let h : PrimalSpace 1 → EReal := fun _ ↦ 0; let g : PrimalSpace 1 → ℝ := fun _ ↦ 0
  let C : ℝ := (10 : ℝ)⁻¹ ^ 10; let ρ : ℕ → ℝ := fun _ ↦ 1
  let μ : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 8 else 5 / (10 ^ 6 : ℝ)
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = 10 ^ 6 := ⟨10 ^ 6, rfl⟩
  let wSeq : ℕ → Unit → JointSpace 1 := fun k _ ↦ (c5ceStep h g μ 1 k).1
  let GSeq : ℕ → Unit → PrimalSpace 1 := fun k _ ↦ (c5ceStep h g μ 1 k).2
  obtain ⟨hf_diff, hf_grad, hf_lip, hf_bd⟩ := c5ceF_grad_props
  have hg_eq : realToEReal g = h := funext fun x ↦ realToEReal_apply g x
  have hnorm_mul : ∀ r : ℝ, ‖r • c5ceE0‖ = |r| := fun r ↦ by
    rw [norm_smul, show ‖c5ceE0‖ = 1 by simp [c5ceE0], mul_one, Real.norm_eq_abs]
  have hsingle : ∀ r : ℝ, EuclideanSpace.single (0 : Fin 1) r = r • c5ceE0 := fun r ↦ by
    ext i; fin_cases i; simp [c5ceE0]
  have hzero_prop : TauCeti.IsProper h := TauCeti.isProper_coe (fun _ ↦ 0)
  have hzero_lsc : LowerSemicontinuous h := continuous_const.lowerSemicontinuous
  have hzero_conv : Convex ℝ (VariationalAnalysis.epigraph h) :=
    hg_eq ▸ realToEReal_convex_epigraph' (convexOn_const 0 convex_univ)
  have hzero_sub : ∀ x v : PrimalSpace 1, v ∈ generalSubdiff h x → v = 0 := fun x v hv ↦ by
    rw [generalSubdiff_eq_subdifferential_of_convex hzero_conv x,
      TauCeti.mem_subdifferential_iff] at hv
    have hv_le := hv.2.2 (x + v)
    simp only [h, add_sub_cancel_left, innerₗ_apply_apply, zero_add] at hv_le
    change ((⟪v, v⟫ : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) at hv_le
    rw [EReal.coe_le_coe_iff, real_inner_self_eq_norm_sq] at hv_le
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
  have hc_adj : ∀ x : PrimalSpace 1, constraintAdjoint c x = 0 := fun x ↦ by
    rw [constraintAdjoint_def, fderiv_const_apply (0 : ConstraintSpace 1), map_zero]
  have hprimal_inf0 : sInf (Set.range (primalObj c5ceF h g)) = (0 : EReal) := by
    refine le_antisymm (sInf_le ⟨0, by simp [c5ceF, h, g]⟩) (le_sInf ?_)
    rintro _ ⟨x, rfl⟩
    simp only [primalObj_apply, h, g, sub_zero, add_zero, EReal.coe_nonneg]
    have h1 : 1 ≤ Real.sqrt ((x 0) ^ 2 + 1) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg (x 0)])
    dsimp [c5ceF]; linarith
  have hAss : HasBoundedSmoothComponents c5ceF c h g 1 0 C 1 :=
    { proper_h := hzero_prop, lsc_h := hzero_lsc, convex_h := hzero_conv
      convex_g := convexOn_const 0 convex_univ
      feasible_nonempty := ⟨0, mem_feasibleSet_iff.mpr rfl⟩
      primal_bddBelow := hprimal_inf0 ▸ EReal.coe_ne_bot 0, nonneg_Lf := zero_le_one
      nonneg_Lc := le_rfl, pos_C := by dsimp [C]; positivity, pos_G := zero_lt_one
      diff_f := hf_diff, lip_grad_f := hf_lip, diff_c := differentiable_const 0
      lip_adj_c := fun x y ↦ by simp [hc_adj x, hc_adj y], bound_grad_f := hf_bd
      bound_subdiff_h := fun x vh hvh ↦ by rw [hzero_sub x vh hvh]; norm_num
      bound_subdiff_g := fun x vg hvg ↦ by rw [hg_eq] at hvg; rw [hzero_sub x vg hvg]; norm_num
      bound_adj_c := fun x ↦ by simp [hc_adj x]
      bound_c := fun x ↦ by
        have hc0 : c x = 0 := rfl; rw [hc0, norm_zero]; dsimp [C]; positivity }
  have hb : HasMonotoneStepBounds ρ μ 1 1 1 C 0 1 :=
    { pos_rho0 := zero_lt_one, rho0_le := fun _ ↦ le_rfl, mono_rho := fun _ ↦ le_rfl
      pos_mu := fun k ↦ by dsimp [μ]; split_ifs <;> norm_num
      anti_mu := fun k ↦ by dsimp [μ]; split_ifs <;> norm_num
      mu_mul_smooth_le := fun k ↦ by
        rw [penaltySmoothConst_def, tildeL_def]; dsimp [μ, ρ]; split_ifs <;> norm_num
      pos_beta := zero_lt_one, beta_le_one := le_rfl }
  have hprox0 : ∀ r > 0, ∀ z : PrimalSpace 1, proxOp r h z = z := fun r hr z ↦ by
    rw [proxOp_def, TauCeti.proximalMap_eq_self_iff_forall_le hzero_prop hzero_conv hzero_lsc
      (Real.toNNReal_pos.mpr hr) z]
    exact fun _ ↦ le_rfl
  have hstep_fst_snd : ∀ k : ℕ, (wSeq k ()).fst = (wSeq k ()).snd ∧
      (wSeq (k + 1) ()).fst = (wSeq k ()).fst - μ k • GSeq k () := fun k ↦ by
    induction k with
    | zero =>
        have hx1 : (wSeq 1 ()).fst = -(μ 0 • GSeq 0 ()) := by
          change (mosspJointStep h g (μ 0) 1 0 (GSeq 0 ())).fst = _
          rw [mosspJointStep_fst, mosspStepX_apply, hprox0 (μ 0) (hb.pos_mu 0)]; simp
        have hz1 : (wSeq 1 ()).snd = (wSeq 1 ()).fst := by
          change (mosspJointStep h g (μ 0) 1 0 (GSeq 0 ())).snd =
            (mosspJointStep h g (μ 0) 1 0 (GSeq 0 ())).fst
          rw [mosspJointStep_snd, mosspJointStep_fst, mosspStepZ_apply, hg_eq,
            hprox0 (μ 0) (hb.pos_mu 0)]; simp
        exact ⟨rfl, by rw [hx1, show (wSeq 0 ()).fst = 0 from rfl, zero_sub]⟩
    | succ k _ =>
        have hz_k1 : (wSeq (k + 1) ()).snd = (wSeq (k + 1) ()).fst := by
          change (mosspJointStep h g (μ k) 1 (wSeq k ()) (GSeq k ())).snd =
            (mosspJointStep h g (μ k) 1 (wSeq k ()) (GSeq k ())).fst
          rw [mosspJointStep_snd, mosspJointStep_fst, mosspStepZ_apply, hg_eq,
            hprox0 (μ k) (hb.pos_mu k)]; simp
        have hx_k2 :
            (wSeq (k + 2) ()).fst = (wSeq (k + 1) ()).fst - μ (k + 1) • GSeq (k + 1) () := by
          change (mosspJointStep h g (μ (k + 1)) 1 (wSeq (k + 1) ()) (GSeq (k + 1) ())).fst = _
          rw [mosspJointStep_fst, mosspStepX_apply, hprox0 (μ (k + 1)) (hb.pos_mu (k + 1)), hz_k1]
        exact ⟨hz_k1.symm, hx_k2⟩
  have hG0 : GSeq 0 () = EuclideanSpace.single (0 : Fin 1) (100 : ℝ) := rfl
  have hx1_val : (wSeq 1 ()).fst 0 = -12.5 := by
    rw [(hstep_fst_snd 0).2, hG0, hsingle 100, show μ 0 = 1 / 8 from rfl]
    simp [show (wSeq 0 ()).fst 0 = 0 from rfl, c5ceE0]; norm_num
  have hx_bound : ∀ j : ℕ, (wSeq (j + 1) ()).fst 0 ≤ -12.5 + (j : ℝ) * (5 / (10 ^ 6 : ℝ)) := by
    intro j
    induction j with
    | zero => simpa using hx1_val.le
    | succ j ih =>
        have hbd0 : |(∇ c5ceF (wSeq (j + 1) ()).fst) 0| ≤ 1 := by
          have h1 := hf_bd (wSeq (j + 1) ()).fst; rw [hf_grad, hnorm_mul] at h1
          rwa [hf_grad, PiLp.smul_apply, smul_eq_mul, show c5ceE0 0 = 1 by simp [c5ceE0], mul_one]
        have hsub : ((wSeq (j + 1) ()).fst - μ (j + 1) • GSeq (j + 1) ()) 0 ≤
            (wSeq (j + 1) ()).fst 0 + 5 / (10 ^ 6 : ℝ) := by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            show GSeq (j + 1) () = ∇ c5ceF (wSeq (j + 1) ()).fst from rfl,
            show μ (j + 1) = 5 / (10 ^ 6 : ℝ) by simp [μ]]
          nlinarith [(abs_le.mp hbd0).1]
        rw [(hstep_fst_snd (j + 1)).2]
        have hcast : ((j + 1 : ℕ) : ℝ) * (5 / (10 ^ 6 : ℝ)) =
            (j : ℝ) * (5 / (10 ^ 6 : ℝ)) + 5 / (10 ^ 6 : ℝ) := by push_cast; ring
        linarith
  have hK_pos : 0 < K := by rw [hK_eq]; positivity
  have hQ_grad : ∀ ρ_val x, ∇ (quadPenalty c5ceF c ρ_val) x = ∇ c5ceF x := fun ρ_val x ↦ by
    rw [gradient_quadPenalty hAss.diff_f hAss.diff_c ρ_val x, hc_adj x]; simp [c]
  have he0 : ‖GSeq 0 () - ∇ (quadPenalty c5ceF c (ρ 0)) (wSeq 0 ()).fst‖ ^ 2 = 10000 := by
    have hgf0 : ∇ c5ceF (wSeq 0 ()).fst = 0 := by
      rw [hf_grad, show (wSeq 0 ()).fst 0 = 0 from rfl]; simp [c5ceD]
    rw [hQ_grad, hgf0, sub_zero, hG0, hsingle 100, hnorm_mul]; norm_num
  have hu_lb : ∀ k < K, 56.25 / 57.25 ≤ ‖mosspUnifiedResidual c5ceF c g (ρ k) (μ k)
      (wSeq k ()).snd (wSeq (k + 1) ()).fst (GSeq k ())‖ ^ 2 := fun k hk ↦ by
    have hu_eq : mosspUnifiedResidual c5ceF c g (ρ k) (μ k) (wSeq k ()).snd
        (wSeq (k + 1) ()).fst (GSeq k ()) = ∇ c5ceF (wSeq (k + 1) ()).fst := by
      rw [mosspUnifiedResidual_def, hQ_grad, hg_eq, hprox0 (μ k) (hb.pos_mu k),
        ← (hstep_fst_snd k).1, (hstep_fst_snd k).2,
        show (wSeq k ()).fst - ((wSeq k ()).fst - μ k • GSeq k ()) = μ k • GSeq k () by abel,
        smul_smul, inv_mul_cancel₀ (hb.pos_mu k).ne', one_smul]
      abel
    rw [hu_eq, hf_grad, hnorm_mul]
    set t := (wSeq (k + 1) ()).fst 0
    have hk_le : (k : ℝ) ≤ (10 ^ 6 : ℝ) := by exact_mod_cast (hk.le.trans_eq hK_eq)
    have ht_sq : 56.25 ≤ t ^ 2 := by nlinarith [hx_bound k]
    have hval : |c5ceD t| ^ 2 = t ^ 2 / (t ^ 2 + 1) := by
      dsimp [c5ceD]
      rw [abs_div, div_pow, sq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        Real.sq_sqrt (by positivity)]
    rw [hval, le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨c5ceF, c, h, g, 1, 0, C, 1, 1, 1, ρ, μ, K, wSeq, GSeq,
    hAss, hb, hK_pos, fun _ ↦ by simp [h], fun _ _ ↦ rfl,
    fun _ _ ↦ Integrable.of_finite, fun _ _ ↦ Integrable.of_finite,
    fun _ _ ↦ Integrable.of_finite, fun _ _ ↦ Integrable.of_finite, ?_⟩
  simp only [integral_dirac]
  have hpot0 : potentialVal c5ceF c h g (ρ 0) (μ 0) (wSeq 0 ()) = 0 := by
    have hm0 : moreauEnv (μ 0) (realToEReal g) (wSeq 0 ()).snd = 0 := by
      have heq := moreauEnv_eq_toReal_add_div_of_convex (realToEReal_isProper' g)
        (realToEReal_lsc' hAss.convex_g) (realToEReal_convex_epigraph' hAss.convex_g)
        (hb.pos_mu 0) (wSeq 0 ()).snd
      have hpg : proxOp (μ 0) (realToEReal g) (wSeq 0 ()).snd = (wSeq 0 ()).snd := by
        rw [hg_eq, hprox0 (μ 0) (hb.pos_mu 0)]
      rw [hpg, sub_self, norm_zero] at heq; simpa [realToEReal_apply, g] using heq
    rw [potentialVal_def, quadPenalty_apply, show c5ceF (wSeq 0 ()).fst = 0 by
      simp [c5ceF, show (wSeq 0 ()).fst 0 = 0 from rfl], show c (wSeq 0 ()).fst = 0 from rfl,
      hm0, show (h (wSeq 0 ()).fst).toReal = 0 by simp [h], (hstep_fst_snd 0).1]
    simp
  have hlow_eq : potentialLowerBound c5ceF h g 1 (μ 0) = -1 / 16 := by
    rw [potentialLowerBound_def, primalInf_def, hprimal_inf0]; norm_num [μ]
  have hsum_e : ∑ k ∈ Finset.range K,
      ‖GSeq k () - ∇ (quadPenalty c5ceF c (ρ k)) (wSeq k ()).fst‖ ^ 2 = 10000 :=
    (Finset.sum_eq_single 0 (fun k _ hk0 ↦ by
      cases k with
      | zero => exact absurd rfl hk0
      | succ k =>
          rw [hQ_grad, show GSeq (k + 1) () = ∇ c5ceF (wSeq (k + 1) ()).fst from rfl,
            sub_self, norm_zero]; norm_num)
      fun hk0 ↦ absurd (Finset.mem_range.mpr hK_pos) hk0).trans he0
  have hsum_drift : ∑ k ∈ Finset.range K,
      ((ρ (k + 1) - ρ k) / 2 * C ^ 2 + smoothingDrift (μ k) (μ (k + 1)) C (wSeq (k + 1) ())) =
      |1 / 8 - 5 / (10 ^ 6 : ℝ)| / (2 * (5 / (10 ^ 6 : ℝ)) ^ 2) * C ^ 2 := by
    refine (Finset.sum_eq_single 0 (fun k _ hk0 ↦ ?_)
      fun hk0 ↦ absurd (Finset.mem_range.mpr hK_pos) hk0).trans ?_
    · cases k with | zero => exact absurd rfl hk0 | succ k => simp [ρ, μ]
    · simp only [ρ, sub_self, zero_div, zero_mul, zero_add]
      rw [smoothingDrift_def, (hstep_fst_snd 1).1, sub_self, norm_zero]; simp [μ]
  have hsum_u : 56.25 / 57.25 ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      ‖mosspUnifiedResidual c5ceF c g (ρ k) (μ k) (wSeq k ()).snd
        (wSeq (k + 1) ()).fst (GSeq k ())‖ ^ 2 := by
    have hsum_ge : (K : ℝ) * (56.25 / 57.25) ≤ ∑ k ∈ Finset.range K,
        ‖mosspUnifiedResidual c5ceF c g (ρ k) (μ k) (wSeq k ()).snd
          (wSeq (k + 1) ()).fst (GSeq k ())‖ ^ 2 := by
      calc (K : ℝ) * (56.25 / 57.25)
          = ∑ _k ∈ Finset.range K, (56.25 / 57.25 : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun k hk ↦ hu_lb k (Finset.mem_range.mp hk)
    have hK_ne : (K : ℝ) ≠ 0 := by positivity
    calc (56.25 / 57.25 : ℝ) = (K : ℝ)⁻¹ * ((K : ℝ) * (56.25 / 57.25)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  rw [hpot0, hlow_eq, hsum_e, hsum_drift, show μ K = 5 / (10 ^ 6 : ℝ) by simp [μ, hK_pos.ne']]
  have hrhs_lt : 24 * (1 / 16 + (1 : ℝ)⁻¹ ^ 2) / (5 / (10 ^ 6 : ℝ) * K) * (0 - (-1 / 16)) +
      (3 + 24 * (1 / 16 + (1 : ℝ)⁻¹ ^ 2)) / K * 10000 +
      24 * (1 / 16 + (1 : ℝ)⁻¹ ^ 2) / (5 / (10 ^ 6 : ℝ) * K) *
        (|1 / 8 - 5 / (10 ^ 6 : ℝ)| / (2 * (5 / (10 ^ 6 : ℝ)) ^ 2) * C ^ 2) <
      56.25 / 57.25 := by rw [hK_eq]; dsimp [C]; norm_num
  exact hrhs_lt.trans_le hsum_u

end Counterexample

end Papers.arxiv_2605_29635

end
