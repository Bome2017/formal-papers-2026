module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_14731.Trajectories

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Pass Fresh-Sample SGD with Replacement under Heterogeneous Smoothness

This module formalizes Section 5 and Appendix I setup for fresh-sample SGD from `arXiv:2607.14731v1`
under standard Lean axioms: the heterogeneous smoothness problem class
`\mathcal{P}_{\zeta_\star, \tau}^{H, \hat{H}, B, \sigma}` (`InHeteroSmoothClassAt`,
`InHeteroSmoothClass`), serial multi-pass fresh-sample SGD with replacement (`freshSGD`,
`freshSGDOutput`), its joint client/sample filtration laws (`freshStepLaw`, `freshHistLaw`), its
known upper bound (`\label{eq:old_sgd_rate}`, `freshSGDOutput_upper_bound`), and the universal
small-stepsize `(H / 2) * B ^ 2` infimum cap (`inf_stepsize_freshSGD_le_half_H_B_sq`).
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. Heterogeneous Smoothness Problem Class -/

section HeteroSmoothClass

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Heterogeneous smoothness problem class
`\mathcal{P}_{\zeta_\star, \tau}^{H, \hat{H}, B, \sigma}` witnessed at global minimizer `xStar`:
each client objective `F_m` is `H_m`-smooth with `\hat{H} = \max_{m \in [M]} H_m`, the global
average objective `F` is `H`-smooth, and all base convexity, bounded-optimum, variance,
`\zeta_\star`, and `\tau` assumptions hold. -/
def InHeteroSmoothClassAt (P : ProblemInstance M d 𝒵) (H Hhat B σ ζStar τ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (H_client : Fin M → ℝ) (hne : (Finset.univ : Finset (Fin M)).Nonempty),
    Hhat = (Finset.univ : Finset (Fin M)).sup' hne H_client ∧
    (∀ m : Fin M, TauCeti.HasLipschitzGrad (H_client m) (P.F m) (P.gradF m)) ∧
    TauCeti.HasLipschitzGrad H P.globalObj P.globalGrad ∧
    InZetaStarTauClassAt P Hhat B σ ζStar τ xStar

/-- Definitional unfolding of `InHeteroSmoothClassAt`. -/
theorem inHeteroSmoothClassAt_def (P : ProblemInstance M d 𝒵) (H Hhat B σ ζStar τ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar =
      ∃ (H_client : Fin M → ℝ) (hne : (Finset.univ : Finset (Fin M)).Nonempty),
        Hhat = (Finset.univ : Finset (Fin M)).sup' hne H_client ∧
        (∀ m : Fin M, TauCeti.HasLipschitzGrad (H_client m) (P.F m) (P.gradF m)) ∧
        TauCeti.HasLipschitzGrad H P.globalObj P.globalGrad ∧
        InZetaStarTauClassAt P Hhat B σ ζStar τ xStar := by rfl

/-- Equivalence characterization of `InHeteroSmoothClassAt`. -/
@[simp]
theorem inHeteroSmoothClassAt_iff {P : ProblemInstance M d 𝒵} {H Hhat B σ ζStar τ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar ↔
      ∃ (H_client : Fin M → ℝ) (hne : (Finset.univ : Finset (Fin M)).Nonempty),
        Hhat = (Finset.univ : Finset (Fin M)).sup' hne H_client ∧
        (∀ m : Fin M, TauCeti.HasLipschitzGrad (H_client m) (P.F m) (P.gradF m)) ∧
        TauCeti.HasLipschitzGrad H P.globalObj P.globalGrad ∧
        InZetaStarTauClassAt P Hhat B σ ζStar τ xStar := by rfl

/-- Existential heterogeneous smoothness problem class
`\mathcal{P}_{\zeta_\star, \tau}^{H, \hat{H}, B, \sigma}`. -/
def InHeteroSmoothClass (P : ProblemInstance M d 𝒵) (H Hhat B σ ζStar τ : ℝ) : Prop :=
  ∃ xStar, InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar

/-- Definitional unfolding of `InHeteroSmoothClass`. -/
theorem inHeteroSmoothClass_def (P : ProblemInstance M d 𝒵) (H Hhat B σ ζStar τ : ℝ) :
    InHeteroSmoothClass P H Hhat B σ ζStar τ =
      ∃ xStar, InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar := by rfl

/-- Equivalence characterization of `InHeteroSmoothClass`. -/
@[simp]
theorem inHeteroSmoothClass_iff {P : ProblemInstance M d 𝒵} {H Hhat B σ ζStar τ : ℝ} :
    InHeteroSmoothClass P H Hhat B σ ζStar τ ↔
      ∃ xStar, InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar := by rfl

/-- Characterization of `InHeteroSmoothClassAt` via `InZetaStarTauClassAt P Hhat B σ ζStar τ xStar`
together with `H`-smoothness of `P.globalObj`. -/
theorem inHeteroSmoothClassAt_iff_inZetaStarTauClassAt {P : ProblemInstance M d 𝒵}
    {H Hhat B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)} :
    InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar ↔
      InZetaStarTauClassAt P Hhat B σ ζStar τ xStar ∧
        TauCeti.HasLipschitzGrad H P.globalObj P.globalGrad := by
  refine ⟨fun ⟨_, _, _, _, hGlob, hZ⟩ ↦ ⟨hZ, hGlob⟩, fun ⟨hZ, hGlob⟩ ↦ ?_⟩
  have hZ' := inZetaStarTauClassAt_iff.mp hZ
  have : Nonempty (Fin M) := hZ'.1.nonempty_finM
  exact ⟨fun _ ↦ Hhat, Finset.univ_nonempty, by simp, fun m ↦ hZ'.1.hasLipschitzGrad m, hGlob, hZ⟩

namespace InHeteroSmoothClassAt

variable {P : ProblemInstance M d 𝒵} {H Hhat B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- Forgetting the specific witness `xStar` yields `InHeteroSmoothClass`. -/
theorem inHeteroSmoothClass (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar) :
    InHeteroSmoothClass P H Hhat B σ ζStar τ := ⟨xStar, h⟩

/-- Underlying `InZetaStarTauClassAt` membership at worst-client smoothness `Hhat`. -/
theorem inZetaStarTauClassAt (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar) :
    InZetaStarTauClassAt P Hhat B σ ζStar τ xStar :=
  (inHeteroSmoothClassAt_iff_inZetaStarTauClassAt.mp h).1

/-- Underlying `InProblemClassAt` membership at worst-client smoothness `Hhat`. -/
theorem inProblemClassAt (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar) :
    InProblemClassAt P Hhat B σ xStar :=
  (inZetaStarTauClassAt_iff.mp h.inZetaStarTauClassAt).1

/-- `H`-smoothness of the global average objective `P.globalObj`. -/
theorem hasLipschitzGrad_globalObj_H (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar) :
    TauCeti.HasLipschitzGrad H P.globalObj P.globalGrad :=
  (inHeteroSmoothClassAt_iff_inZetaStarTauClassAt.mp h).2

/-- Optimal first-order heterogeneity `HasOptHeterogeneity P xStar ζStar`. -/
theorem hasOptHeterogeneity (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar) :
    HasOptHeterogeneity P xStar ζStar :=
  (inZetaStarTauClassAt_iff.mp h.inZetaStarTauClassAt).2.1

/-- Second-order heterogeneity `HasSecondOrderHeterogeneity P τ`. -/
theorem hasSecondOrderHeterogeneity (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar) :
    HasSecondOrderHeterogeneity P τ :=
  (inZetaStarTauClassAt_iff.mp h.inZetaStarTauClassAt).2.2

end InHeteroSmoothClassAt

end HeteroSmoothClass

/-! ### 2. Multi-Pass Fresh-Sample SGD with Replacement & Joint Sample Law -/

/-- Joint single-step draw `(m_t, z_t) ∈ Fin M × 𝒵` of a uniform client index and fresh sample. -/
abbrev FreshStepSample (M : ℕ) (𝒵 : Type*) := Fin M × 𝒵

/-- `t`-step sample history `((m_0, z_0), ..., (m_{t-1}, z_{t-1}))` for fresh-sample SGD. -/
abbrev FreshHist (M : ℕ) (𝒵 : Type*) (t : ℕ) := Fin t → FreshStepSample M 𝒵

/-- Prefix projection from a `t`-step fresh-sample history to an `s`-step history (`s ≤ t`). -/
def freshHistPrefix {M : ℕ} {𝒵 : Type*} {s t : ℕ} (hst : s ≤ t)
    (ω : FreshHist M 𝒵 t) : FreshHist M 𝒵 s :=
  fun j ↦ ω (Fin.castLE hst j)

/-- Definitional formula for `freshHistPrefix`. -/
theorem freshHistPrefix_def {M : ℕ} {𝒵 : Type*} {s t : ℕ} (hst : s ≤ t) (ω : FreshHist M 𝒵 t) :
    freshHistPrefix hst ω = fun j ↦ ω (Fin.castLE hst j) := by rfl

/-- Pointwise evaluation of `freshHistPrefix`. -/
theorem freshHistPrefix_apply {M : ℕ} {𝒵 : Type*} {s t : ℕ} (hst : s ≤ t)
    (ω : FreshHist M 𝒵 t) (j : Fin s) :
    freshHistPrefix hst ω j = ω (Fin.castLE hst j) := by rfl

section FreshLawsAndAlgorithm

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Mixture law `\sum_{m=1}^M \frac{1}{M} (\delta_m \otimes \mathcal{D}_m)` of one fresh-sample
step `(m_t, z_t)` with `m_t \sim \mathrm{Unif}([M])` and `z_t \sim \mathcal{D}_{m_t}`. -/
def ProblemInstance.freshStepLaw (P : ProblemInstance M d 𝒵) : Measure (FreshStepSample M 𝒵) :=
  ∑ m : Fin M, ((M : ENNReal)⁻¹) • ((Measure.dirac m).prod (P.dist m))

/-- Definitional unfolding of `ProblemInstance.freshStepLaw`. -/
theorem ProblemInstance.freshStepLaw_def (P : ProblemInstance M d 𝒵) :
    P.freshStepLaw = ∑ m : Fin M, ((M : ENNReal)⁻¹) • ((Measure.dirac m).prod (P.dist m)) := by rfl

/-- Product law `\bigotimes_{s=0}^{t-1} P.\mathrm{freshStepLaw}` over `t` independent fresh-sample
draws with replacement. -/
def ProblemInstance.freshHistLaw (P : ProblemInstance M d 𝒵) (t : ℕ) : Measure (FreshHist M 𝒵 t) :=
  Measure.pi fun _ : Fin t ↦ P.freshStepLaw

/-- Definitional unfolding of `ProblemInstance.freshHistLaw`. -/
theorem ProblemInstance.freshHistLaw_def (P : ProblemInstance M d 𝒵) (t : ℕ) :
    P.freshHistLaw t = Measure.pi fun _ : Fin t ↦ P.freshStepLaw := by rfl

private lemma measurableEmbedding_prodMk_left (m : Fin M) :
    MeasurableEmbedding (fun z : 𝒵 ↦ (m, z)) := by
  refine ⟨fun _ _ h ↦ (Prod.mk.inj h).2, measurable_const.prodMk measurable_id, fun s hs ↦ ?_⟩
  have himg : (fun z : 𝒵 ↦ (m, z)) '' s = ({m} : Set (Fin M)) ×ˢ s := by
    ext ⟨m', z⟩; simp [eq_comm, and_comm]
  rw [himg]; exact (measurableSet_singleton m).prod hs

private lemma dirac_prod_eq_map (m : Fin M) (ν : Measure 𝒵) [IsProbabilityMeasure ν] :
    (Measure.dirac m).prod ν = ν.map (fun z : 𝒵 ↦ (m, z)) := by
  have hm_meas : Measurable (fun z : 𝒵 ↦ (m, z)) := measurable_const.prodMk measurable_id
  have : IsProbabilityMeasure (ν.map (fun z : 𝒵 ↦ (m, z))) :=
    ⟨by rw [Measure.map_apply hm_meas MeasurableSet.univ]; simp⟩
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.prod_prod, Measure.map_apply hm_meas (hs.prod ht)]
  by_cases hm : m ∈ s <;> simp [Measure.dirac_apply' m hs, hm]

private lemma piFinSuccAbove_last_symm_eq_snoc {α : Type*} [MeasurableSpace α] {t : ℕ}
    (p : α) (ω : Fin t → α) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ α) (Fin.last t)).symm (p, ω) =
      Fin.snoc ω p := by
  funext i
  refine Fin.lastCases (by simp) (fun j ↦ ?_) i
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, ← Fin.succAbove_last]

/-- **Serial Multi-Pass Fresh-Sample SGD with Replacement** (`neurips_2026.tex:935–945`):
initialized at `x_0 = 0`, at step `t` draws `(m_t, z_t) \sim P.\mathrm{freshStepLaw}` and updates
`x_{t+1} = x_t - \eta \nabla f(x_t; z_t)`. -/
def freshSGD (P : ProblemInstance M d 𝒵) (η : ℝ) :
    (t : ℕ) → FreshHist M 𝒵 t → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | t + 1, ω' =>
    let xPrev := freshSGD P η t (Fin.init ω')
    xPrev - η • P.gradLoss xPrev (ω' (Fin.last t)).2

/-- Initialization `freshSGD P η 0 ω = 0`. -/
@[simp]
theorem freshSGD_zero (P : ProblemInstance M d 𝒵) (η : ℝ) (ω : FreshHist M 𝒵 0) :
    freshSGD P η 0 ω = 0 := by rfl

/-- One-step recursion for `freshSGD`. -/
theorem freshSGD_succ (P : ProblemInstance M d 𝒵) (η : ℝ) (t : ℕ)
    (ω' : FreshHist M 𝒵 (t + 1)) :
    freshSGD P η (t + 1) ω' =
      freshSGD P η t (Fin.init ω') -
        η • P.gradLoss (freshSGD P η t (Fin.init ω')) (ω' (Fin.last t)).2 := by rfl

/-- Evaluation of `freshSGD` on `Fin.snoc ω p`. -/
@[simp]
theorem freshSGD_snoc (P : ProblemInstance M d 𝒵) (η : ℝ) (t : ℕ)
    (ω : FreshHist M 𝒵 t) (p : FreshStepSample M 𝒵) :
    freshSGD P η (t + 1) (Fin.snoc ω p) =
      freshSGD P η t ω - η • P.gradLoss (freshSGD P η t ω) p.2 := by
  simp [freshSGD_succ]

/-- **Time-averaged Fresh-Sample SGD output** `\bar{x}_N = \frac{1}{N} \sum_{t=0}^{N-1} x_t`. -/
def freshSGDOutput (P : ProblemInstance M d 𝒵) (N : ℕ) (η : ℝ)
    (ω : FreshHist M 𝒵 N) : EuclideanSpace ℝ (Fin d) :=
  finAvgVec (fun s : Fin N ↦ freshSGD P η s.1 (freshHistPrefix s.2.le ω))

/-- Definitional formula for `freshSGDOutput`. -/
theorem freshSGDOutput_def (P : ProblemInstance M d 𝒵) (N : ℕ) (η : ℝ)
    (ω : FreshHist M 𝒵 N) :
    freshSGDOutput P N η ω =
      finAvgVec (fun s : Fin N ↦ freshSGD P η s.1 (freshHistPrefix s.2.le ω)) := by rfl

namespace InProblemClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- Under `InProblemClassAt`, `P.freshStepLaw` is a probability measure. -/
theorem isProbabilityMeasure_freshStepLaw (h : InProblemClassAt P H B σ xStar) :
    IsProbabilityMeasure P.freshStepLaw := by
  refine ⟨?_⟩
  rw [ProblemInstance.freshStepLaw_def]
  have happ : ∀ s : Finset (Fin M),
      (∑ m ∈ s, ((M : ENNReal)⁻¹) • ((Measure.dirac m).prod (P.dist m))) univ =
        ∑ m ∈ s, (M : ENNReal)⁻¹ * (((Measure.dirac m).prod (P.dist m)) univ) :=
    fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
      simp [Finset.sum_insert ha, ih, smul_apply]
  rw [happ]
  have hprod_one : ∀ m : Fin M, ((Measure.dirac m).prod (P.dist m)) univ = 1 := fun m ↦ by
    have : IsProbabilityMeasure (P.dist m) := h.isProbabilityMeasure m
    exact measure_univ
  simp_rw [hprod_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h.M_pos.ne') (ENNReal.natCast_ne_top M)

/-- Under `InProblemClassAt`, `P.freshHistLaw t` is a probability measure for every `t`. -/
theorem isProbabilityMeasure_freshHistLaw (h : InProblemClassAt P H B σ xStar) (t : ℕ) :
    IsProbabilityMeasure (P.freshHistLaw t) := by
  have : IsProbabilityMeasure P.freshStepLaw := h.isProbabilityMeasure_freshStepLaw
  rw [ProblemInstance.freshHistLaw_def]; infer_instance

/-- Integrability on `P.freshStepLaw` from client-wise integrability on `P.dist m`. -/
theorem integrable_freshStepLaw (h : InProblemClassAt P H B σ xStar)
    {E : Type*} [NormedAddCommGroup E] {g : FreshStepSample M 𝒵 → E}
    (hg : ∀ m : Fin M, Integrable (fun z ↦ g (m, z)) (P.dist m)) :
    Integrable g P.freshStepLaw := by
  rw [ProblemInstance.freshStepLaw_def]
  refine integrable_finsetSum_measure.mpr fun m _ ↦ ?_
  have : IsProbabilityMeasure (P.dist m) := h.isProbabilityMeasure m
  rw [dirac_prod_eq_map m (P.dist m)]
  exact ((measurableEmbedding_prodMk_left m).integrable_map_iff.mpr (hg m)).smul_measure
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr h.M_pos.ne'))

/-- Bochner expectation formula on `P.freshStepLaw`. -/
theorem integral_freshStepLaw (h : InProblemClassAt P H B σ xStar)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : FreshStepSample M 𝒵 → E}
    (hg : ∀ m : Fin M, Integrable (fun z ↦ g (m, z)) (P.dist m)) :
    ∫ p, g p ∂P.freshStepLaw = finAvgVec (fun m : Fin M ↦ ∫ z, g (m, z) ∂(P.dist m)) := by
  have hterm : ∀ m : Fin M,
      Integrable g (((M : ENNReal)⁻¹) • ((Measure.dirac m).prod (P.dist m))) := fun m ↦ by
    have : IsProbabilityMeasure (P.dist m) := h.isProbabilityMeasure m
    rw [dirac_prod_eq_map m (P.dist m)]
    exact ((measurableEmbedding_prodMk_left m).integrable_map_iff.mpr (hg m)).smul_measure
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr h.M_pos.ne'))
  rw [ProblemInstance.freshStepLaw_def, integral_finsetSum_measure fun m _ ↦ hterm m,
    finAvgVec_def, Fintype.card_fin, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have : IsProbabilityMeasure (P.dist m) := h.isProbabilityMeasure m
  rw [integral_smul_measure, dirac_prod_eq_map m (P.dist m),
    (measurableEmbedding_prodMk_left m).integral_map g, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Scalar expectation formula on `P.freshStepLaw`. -/
theorem integral_freshStepLaw_real (h : InProblemClassAt P H B σ xStar)
    {g : FreshStepSample M 𝒵 → ℝ}
    (hg : ∀ m : Fin M, Integrable (fun z ↦ g (m, z)) (P.dist m)) :
    ∫ p, g p ∂P.freshStepLaw = finAvg (fun m : Fin M ↦ ∫ z, g (m, z) ∂(P.dist m)) := by
  rw [← finAvgVec_eq_finAvg]; exact h.integral_freshStepLaw hg

/-- **Unbiasedness of Fresh-Sample SGD gradient**:
`\mathbb{E}_{(m, z) \sim P.\mathrm{freshStepLaw}}[\nabla f(x; z)] = \nabla F(x)`. -/
theorem unbiased_freshStepLaw (h : InProblemClassAt P H B σ xStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : FreshStepSample M 𝒵 ↦ P.gradLoss x p.2) P.freshStepLaw ∧
      ∫ p, P.gradLoss x p.2 ∂P.freshStepLaw = P.globalGrad x := by
  refine ⟨h.integrable_freshStepLaw fun m ↦ h.integrable_gradLoss m x, ?_⟩
  rw [h.integral_freshStepLaw fun m ↦ h.integrable_gradLoss m x, ProblemInstance.globalGrad_def]
  congr 1; ext m i; rw [h.unbiased m x]

/-- Integrability of `‖\nabla f(x; z)‖ ^ 2` under `P.freshStepLaw`. -/
theorem integrable_gradLoss_norm_sq_freshStepLaw (h : InProblemClassAt P H B σ xStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : FreshStepSample M 𝒵 ↦ ‖P.gradLoss x p.2‖ ^ 2) P.freshStepLaw :=
  h.integrable_freshStepLaw fun m ↦ h.integrable_gradLoss_norm_sq m x

/-- **Second-moment bound at `xStar`** (`neurips_2026.tex:948–950`):
`\mathbb{E}[\|\nabla f(x^\star; z_t)\|^2] \le \sigma^2 + \zeta_\star^2`. -/
theorem second_moment_freshStepLaw_xStar_le (h : InProblemClassAt P H B σ xStar)
    {ζStar : ℝ} (hζ : HasOptHeterogeneity P xStar ζStar) :
    ∫ p, ‖P.gradLoss xStar p.2‖ ^ 2 ∂P.freshStepLaw ≤ σ ^ 2 + ζStar ^ 2 := by
  have : Nonempty (Fin M) := h.nonempty_finM
  rw [h.integral_freshStepLaw_real fun m ↦ h.integrable_gradLoss_norm_sq m xStar]
  have hle := finAvg_mono fun m ↦ h.second_moment_le m xStar
  rw [finAvg_add, finAvg_const] at hle
  linarith [(hasOptHeterogeneity_iff.mp hζ).2]

/-- **General second-moment bound on `P.freshStepLaw`**:
`\mathbb{E}[\|\nabla f(x; z)\|^2] \le 4 H (F(x) - F(x^\star)) + \sigma^2 + 2 \zeta_\star^2`. -/
theorem second_moment_freshStepLaw_le (h : InProblemClassAt P H B σ xStar)
    {ζStar : ℝ} (hζ : HasOptHeterogeneity P xStar ζStar) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ p, ‖P.gradLoss x p.2‖ ^ 2 ∂P.freshStepLaw ≤
      4 * H * (P.globalObj x - P.globalObj xStar) + σ ^ 2 + 2 * ζStar ^ 2 := by
  have : Nonempty (Fin M) := h.nonempty_finM
  rw [h.integral_freshStepLaw_real fun m ↦ h.integrable_gradLoss_norm_sq m x]
  have hm_le : ∀ m : Fin M, ∫ z, ‖P.gradLoss x z‖ ^ 2 ∂(P.dist m) ≤
      (4 * H * P.bregmanDiv m x xStar + 2 * ‖P.gradF m xStar‖ ^ 2) + σ ^ 2 := fun m ↦ by
    have hsec := h.second_moment_le m x
    have hsplit : ‖P.gradF m x‖ ^ 2 ≤
        2 * ‖P.gradF m x - P.gradF m xStar‖ ^ 2 + 2 * ‖P.gradF m xStar‖ ^ 2 := by
      simpa only [sub_add_cancel] using
        norm_add_sq_le_two_mul_add_two_mul (P.gradF m x - P.gradF m xStar) (P.gradF m xStar)
    linarith [h.norm_gradF_sub_sq_le_two_mul_bregmanDiv m x xStar, h.H_nonneg]
  have havg := finAvg_mono hm_le
  rw [finAvg_add, finAvg_add, finAvg_const, finAvg_const_mul, finAvg_const_mul] at havg
  have hbreg : finAvg (fun m : Fin M ↦ P.bregmanDiv m x xStar) =
      P.globalObj x - P.globalObj xStar := by
    have hexp : (fun m : Fin M ↦ P.bregmanDiv m x xStar) =
        fun m ↦ (P.F m x - P.F m xStar) - ⟪P.gradF m xStar, x - xStar⟫ :=
      funext fun m ↦ ProblemInstance.bregmanDiv_def P m x xStar
    rw [hexp, finAvg_sub, finAvg_sub, ← ProblemInstance.globalObj_def,
      ← ProblemInstance.globalObj_def, ← inner_finAvgVec_left,
      ← ProblemInstance.globalGrad_def, h.globalGrad_xStar, inner_zero_left, sub_zero]
  rw [hbreg] at havg
  linarith [(hasOptHeterogeneity_iff.mp hζ).2]

private lemma second_moment_freshStepLaw_zero_le (h : InProblemClassAt P H B σ xStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ p, ‖P.gradLoss x p.2‖ ^ 2 ∂P.freshStepLaw ≤
      2 * H ^ 2 * ‖x‖ ^ 2 + (2 * finAvg (fun m : Fin M ↦ ‖P.gradF m 0‖ ^ 2) + σ ^ 2) := by
  have : Nonempty (Fin M) := h.nonempty_finM
  rw [h.integral_freshStepLaw_real fun m ↦ h.integrable_gradLoss_norm_sq m x]
  have hm_le : ∀ m : Fin M, ∫ z, ‖P.gradLoss x z‖ ^ 2 ∂(P.dist m) ≤
      (2 * ‖P.gradF m 0‖ ^ 2 + 2 * H ^ 2 * ‖x‖ ^ 2) + σ ^ 2 := fun m ↦ by
    have hsec := h.second_moment_le m x
    have hlip := (h.hasLipschitzGrad m).lipschitz x 0
    rw [sub_zero] at hlip
    have htri : ‖P.gradF m x‖ ≤ ‖P.gradF m 0‖ + H * ‖x‖ := by
      calc
        ‖P.gradF m x‖ = ‖P.gradF m 0 + (P.gradF m x - P.gradF m 0)‖ := by abel_nf
        _ ≤ ‖P.gradF m 0‖ + ‖P.gradF m x - P.gradF m 0‖ := norm_add_le _ _
        _ ≤ ‖P.gradF m 0‖ + H * ‖x‖ := by linarith
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (mod_am_gm (a := ‖P.gradF m 0‖) (b := H * ‖x‖) zero_lt_one)
    linarith [show (1 + 1 / (1 : ℝ)) * ‖P.gradF m 0‖ ^ 2 + (1 + 1) * (H * ‖x‖) ^ 2 =
      2 * ‖P.gradF m 0‖ ^ 2 + 2 * H ^ 2 * ‖x‖ ^ 2 by ring]
  have havg := finAvg_mono hm_le
  rw [finAvg_add, finAvg_add, finAvg_const, finAvg_const, finAvg_const_mul] at havg
  linarith

private theorem integrable_freshHistLaw_succ_of_le (h : InProblemClassAt P H B σ xStar) {t : ℕ}
    {g : FreshHist M 𝒵 (t + 1) → ℝ} {W : FreshHist M 𝒵 t → ℝ}
    (hg_meas : Measurable g)
    (hcond_int : ∀ ω, Integrable (fun p ↦ g (Fin.snoc ω p)) P.freshStepLaw)
    (hW_int : Integrable W (P.freshHistLaw t))
    (hdom : ∀ ω, ∫ p, ‖g (Fin.snoc ω p)‖ ∂P.freshStepLaw ≤ W ω) :
    Integrable g (P.freshHistLaw (t + 1)) := by
  have : IsProbabilityMeasure P.freshStepLaw := h.isProbabilityMeasure_freshStepLaw
  have : IsProbabilityMeasure (P.freshHistLaw t) := h.isProbabilityMeasure_freshHistLaw t
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ FreshStepSample M 𝒵)
    (Fin.last t)).symm
  have mp : MeasurePreserving e (P.freshStepLaw.prod (P.freshHistLaw t))
      (P.freshHistLaw (t + 1)) := by
    simpa only [e, ProblemInstance.freshHistLaw_def, Fin.succAbove_last] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ P.freshStepLaw) (Fin.last t)).symm
  have heq : (fun q : FreshStepSample M 𝒵 × FreshHist M 𝒵 t ↦ Fin.snoc q.2 q.1) = e :=
    funext fun ⟨p, ω⟩ ↦ (piFinSuccAbove_last_symm_eq_snoc p ω).symm
  have hcomp : (g ∘ e) =
      fun q : FreshStepSample M 𝒵 × FreshHist M 𝒵 t ↦ g (Fin.snoc q.2 q.1) :=
    funext fun ⟨p, ω⟩ ↦ congr_arg g (piFinSuccAbove_last_symm_eq_snoc p ω)
  rw [← mp.integrable_comp_emb e.measurableEmbedding, hcomp]
  have hm_prod :
      Measurable (fun q : FreshStepSample M 𝒵 × FreshHist M 𝒵 t ↦ g (Fin.snoc q.2 q.1)) :=
    hg_meas.comp (heq ▸ e.measurable)
  rw [integrable_prod_iff' hm_prod.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hcond_int, hW_int.mono'
    hm_prod.norm.aestronglyMeasurable.prod_swap.integral_prod_right'
    (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hdom ω

/-- **Fubini / Filtration Tower Identity** for `P.freshHistLaw (t + 1)`. -/
theorem integral_freshHistLaw_succ (h : InProblemClassAt P H B σ xStar) {t : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : FreshHist M 𝒵 (t + 1) → E} (hg : Integrable g (P.freshHistLaw (t + 1))) :
    Integrable (fun ω ↦ ∫ p, g (Fin.snoc ω p) ∂P.freshStepLaw) (P.freshHistLaw t) ∧
      ∫ ω', g ω' ∂(P.freshHistLaw (t + 1)) =
        ∫ ω, (∫ p, g (Fin.snoc ω p) ∂P.freshStepLaw) ∂(P.freshHistLaw t) := by
  have : IsProbabilityMeasure P.freshStepLaw := h.isProbabilityMeasure_freshStepLaw
  have : IsProbabilityMeasure (P.freshHistLaw t) := h.isProbabilityMeasure_freshHistLaw t
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ FreshStepSample M 𝒵)
    (Fin.last t)).symm
  have mp : MeasurePreserving e (P.freshStepLaw.prod (P.freshHistLaw t))
      (P.freshHistLaw (t + 1)) := by
    simpa only [e, ProblemInstance.freshHistLaw_def, Fin.succAbove_last] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ P.freshStepLaw) (Fin.last t)).symm
  have hcomp : (g ∘ e) =
      fun q : FreshStepSample M 𝒵 × FreshHist M 𝒵 t ↦ g (Fin.snoc q.2 q.1) :=
    funext fun ⟨p, ω⟩ ↦ congr_arg g (piFinSuccAbove_last_symm_eq_snoc p ω)
  have hprod : Integrable (fun q : FreshStepSample M 𝒵 × FreshHist M 𝒵 t ↦ g (Fin.snoc q.2 q.1))
      (P.freshStepLaw.prod (P.freshHistLaw t)) := by
    rwa [← hcomp, mp.integrable_comp_emb e.measurableEmbedding]
  refine ⟨hprod.integral_prod_right, ?_⟩
  rw [← mp.integral_comp' g, show (fun q ↦ g (e q)) = fun q ↦ g (Fin.snoc q.2 q.1) from hcomp]
  exact integral_prod_symm _ hprod

private theorem measurePreserving_freshHistPrefix (h : InProblemClassAt P H B σ xStar) {s t : ℕ}
    (hst : s ≤ t) :
    MeasurePreserving (freshHistPrefix (M := M) (𝒵 := 𝒵) hst)
      (P.freshHistLaw t) (P.freshHistLaw s) := by
  have : IsProbabilityMeasure P.freshStepLaw := h.isProbabilityMeasure_freshStepLaw
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hst
    exact MeasurePreserving.id (P.freshHistLaw 0)
  | succ t ih =>
    have : IsProbabilityMeasure (P.freshHistLaw t) := h.isProbabilityMeasure_freshHistLaw t
    rcases Nat.of_le_succ hst with hle | rfl
    · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ FreshStepSample M 𝒵)
        (Fin.last t)
      have mp : MeasurePreserving e (P.freshHistLaw (t + 1))
          (P.freshStepLaw.prod (P.freshHistLaw t)) := by
        simpa only [e, ProblemInstance.freshHistLaw_def, Fin.succAbove_last] using
          measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ P.freshStepLaw) (Fin.last t)
      have hcomp : freshHistPrefix (M := M) (𝒵 := 𝒵) hst =
          freshHistPrefix (M := M) (𝒵 := 𝒵) hle ∘ Prod.snd ∘ e := by
        funext ω' j; simp [e, freshHistPrefix_def, Fin.init]
      rw [hcomp]
      exact (ih hle).comp (measurePreserving_snd.comp mp)
    · exact MeasurePreserving.id (P.freshHistLaw (t + 1))

private theorem integrable_comp_freshHistPrefix (h : InProblemClassAt P H B σ xStar) {s t : ℕ}
    (hst : s ≤ t) {E : Type*} [NormedAddCommGroup E] {g : FreshHist M 𝒵 s → E}
    (hg : Integrable g (P.freshHistLaw s)) :
    Integrable (fun ω : FreshHist M 𝒵 t ↦ g (freshHistPrefix hst ω)) (P.freshHistLaw t) := by
  rw [← (h.measurePreserving_freshHistPrefix hst).map_eq] at hg
  exact hg.comp_measurable (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hst j))

private theorem integral_comp_freshHistPrefix (h : InProblemClassAt P H B σ xStar) {s t : ℕ}
    (hst : s ≤ t) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : FreshHist M 𝒵 s → E} (hg : AEStronglyMeasurable g (P.freshHistLaw s)) :
    ∫ ω : FreshHist M 𝒵 t, g (freshHistPrefix hst ω) ∂(P.freshHistLaw t) =
      ∫ ω₀, g ω₀ ∂(P.freshHistLaw s) := by
  have mp := h.measurePreserving_freshHistPrefix hst
  have hm : Measurable (freshHistPrefix (M := M) (𝒵 := 𝒵) hst) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hst j)
  rw [← mp.map_eq, integral_map hm.aemeasurable]; rwa [mp.map_eq]

/-- Inductive measurability of `freshSGD P η t`. -/
theorem measurable_freshSGD (h : InProblemClassAt P H B σ xStar) (η : ℝ) :
    ∀ t : ℕ, Measurable (freshSGD P η t)
  | 0 => measurable_const
  | t + 1 => by
    have hinit : Measurable (Fin.init : FreshHist M 𝒵 (t + 1) → FreshHist M 𝒵 t) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castSucc j)
    have hx := (h.measurable_freshSGD η t).comp hinit
    have hz : Measurable fun ω' : FreshHist M 𝒵 (t + 1) ↦ (ω' (Fin.last t)).2 :=
      measurable_snd.comp (measurable_pi_apply (Fin.last t))
    exact hx.sub (measurable_const_smul_euclidean η (h.measurable_gradLoss.comp (hx.prodMk hz)))

/-- Measurability of `freshSGDOutput P N η`. -/
theorem measurable_freshSGDOutput (h : InProblemClassAt P H B σ xStar) (N : ℕ) (η : ℝ) :
    Measurable (freshSGDOutput P N η) := by
  have hm_sum : Measurable fun ω : FreshHist M 𝒵 N ↦
      ∑ k : Fin N, freshSGD P η k.1 (freshHistPrefix k.2.le ω) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ (h.measurable_freshSGD η k.1).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.2.le j))
  rw [show freshSGDOutput P N η =
      fun ω ↦ finAvgVec (fun k : Fin N ↦ freshSGD P η k.1 (freshHistPrefix k.2.le ω)) from
    funext (freshSGDOutput_def P N η)]
  simpa only [finAvgVec_def] using
    measurable_const_smul_euclidean (Fintype.card (Fin N) : ℝ)⁻¹ hm_sum

private lemma cond_norm_freshSGD_snoc_le (h : InProblemClassAt P H B σ xStar) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : FreshStepSample M 𝒵 ↦ ‖x - η • P.gradLoss x p.2‖ ^ 2) P.freshStepLaw ∧
      ∫ p, ‖x - η • P.gradLoss x p.2‖ ^ 2 ∂P.freshStepLaw ≤
        (2 + 4 * η ^ 2 * H ^ 2) * ‖x‖ ^ 2 +
          η ^ 2 * (4 * finAvg (fun m : Fin M ↦ ‖P.gradF m 0‖ ^ 2) + 2 * σ ^ 2) := by
  have : IsProbabilityMeasure P.freshStepLaw := h.isProbabilityMeasure_freshStepLaw
  have hgl_sq := h.integrable_gradLoss_norm_sq_freshStepLaw x
  have hm : Measurable fun p : FreshStepSample M 𝒵 ↦ η • P.gradLoss x p.2 :=
    measurable_const_smul_euclidean η ((h.measurable_gradLoss_at x).comp measurable_snd)
  have hsm_sq : Integrable (fun p : FreshStepSample M 𝒵 ↦ ‖η • P.gradLoss x p.2‖ ^ 2)
      P.freshStepLaw := by
    have heq : (fun p : FreshStepSample M 𝒵 ↦ ‖η • P.gradLoss x p.2‖ ^ 2) =
        fun p ↦ η ^ 2 * ‖P.gradLoss x p.2‖ ^ 2 := by ext p; simp [norm_smul, mul_pow]
    rw [heq]; exact hgl_sq.const_mul (η ^ 2)
  have hint : Integrable (fun p : FreshStepSample M 𝒵 ↦ ‖x - η • P.gradLoss x p.2‖ ^ 2)
      P.freshStepLaw :=
    (integrable_norm_sub_sq hm hsm_sq x).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [norm_sub_rev])
  refine ⟨hint, ?_⟩
  have hpt : ∀ p : FreshStepSample M 𝒵,
      ‖x - η • P.gradLoss x p.2‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + (2 * η ^ 2) * ‖P.gradLoss x p.2‖ ^ 2 :=
    fun p ↦ (norm_sub_sq_le_two_mul_add_two_mul _ _).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring)
  have hrhs_int : Integrable
      (fun p : FreshStepSample M 𝒵 ↦ 2 * ‖x‖ ^ 2 + (2 * η ^ 2) * ‖P.gradLoss x p.2‖ ^ 2)
      P.freshStepLaw :=
    (integrable_const (2 * ‖x‖ ^ 2)).add (hgl_sq.const_mul (2 * η ^ 2))
  have hmono := integral_mono hint hrhs_int hpt
  rw [integral_add (integrable_const (2 * ‖x‖ ^ 2)) (hgl_sq.const_mul (2 * η ^ 2)),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  have hsec := h.second_moment_freshStepLaw_zero_le x
  have hmul := mul_le_mul_of_nonneg_left hsec (by positivity : 0 ≤ 2 * η ^ 2)
  linarith only [hmono, hmul]

/-- Inductive square-integrability of `‖freshSGD P η t ω‖ ^ 2` under `P.freshHistLaw t`. -/
theorem integrable_norm_freshSGD_sq (h : InProblemClassAt P H B σ xStar) (η : ℝ) :
    ∀ t : ℕ, Integrable (fun ω : FreshHist M 𝒵 t ↦ ‖freshSGD P η t ω‖ ^ 2) (P.freshHistLaw t)
  | 0 => by
    have : IsProbabilityMeasure (P.freshHistLaw 0) := h.isProbabilityMeasure_freshHistLaw 0
    simp
  | t + 1 => by
    have : IsProbabilityMeasure (P.freshHistLaw t) := h.isProbabilityMeasure_freshHistLaw t
    let C₁ := 2 + 4 * η ^ 2 * H ^ 2
    let C₀ := η ^ 2 * (4 * finAvg (fun m : Fin M ↦ ‖P.gradF m 0‖ ^ 2) + 2 * σ ^ 2)
    have hW : Integrable (fun ω ↦ C₁ * ‖freshSGD P η t ω‖ ^ 2 + C₀) (P.freshHistLaw t) :=
      ((h.integrable_norm_freshSGD_sq η t).const_mul C₁).add (integrable_const C₀)
    refine h.integrable_freshHistLaw_succ_of_le ((h.measurable_freshSGD η (t + 1)).norm.pow_const 2)
      (fun ω ↦ by simpa using (h.cond_norm_freshSGD_snoc_le η (freshSGD P η t ω)).1) hW fun ω ↦ ?_
    simpa only [freshSGD_snoc, Real.norm_of_nonneg (sq_nonneg _)] using
      (h.cond_norm_freshSGD_snoc_le η (freshSGD P η t ω)).2

/-- Square-integrability of `‖freshSGD P η t ω - y‖ ^ 2`. -/
theorem integrable_norm_freshSGD_sub_sq (h : InProblemClassAt P H B σ xStar) (η : ℝ) (t : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω : FreshHist M 𝒵 t ↦ ‖freshSGD P η t ω - y‖ ^ 2) (P.freshHistLaw t) := by
  have : IsProbabilityMeasure (P.freshHistLaw t) := h.isProbabilityMeasure_freshHistLaw t
  exact integrable_norm_sub_sq (h.measurable_freshSGD η t) (h.integrable_norm_freshSGD_sq η t) y

/-- Square-integrability of `‖freshSGDOutput P N η ω‖ ^ 2`. -/
theorem integrable_norm_freshSGDOutput_sq (h : InProblemClassAt P H B σ xStar) (N : ℕ) (η : ℝ) :
    Integrable (fun ω : FreshHist M 𝒵 N ↦ ‖freshSGDOutput P N η ω‖ ^ 2) (P.freshHistLaw N) := by
  have hk : ∀ k : Fin N,
      Integrable (fun ω : FreshHist M 𝒵 N ↦ ‖freshSGD P η k.1 (freshHistPrefix k.2.le ω)‖ ^ 2)
        (P.freshHistLaw N) :=
    fun k ↦ h.integrable_comp_freshHistPrefix k.2.le (h.integrable_norm_freshSGD_sq η k.1)
  have havg : Integrable (fun ω : FreshHist M 𝒵 N ↦
      finAvg (fun k : Fin N ↦ ‖freshSGD P η k.1 (freshHistPrefix k.2.le ω)‖ ^ 2))
      (P.freshHistLaw N) := by
    simp only [finAvg_def]
    exact (integrable_finsetSum Finset.univ fun k _ ↦ hk k).const_mul _
  refine havg.mono' (((h.measurable_freshSGDOutput N η).norm.pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), freshSGDOutput_def]
  exact sq_norm_finAvgVec_le _

private theorem integrable_comp_freshHistLaw_of_hasLipschitzGrad
    (h : InProblemClassAt P H B σ xStar) {t : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f g)
    {X : FreshHist M 𝒵 t → EuclideanSpace ℝ (Fin d)}
    (hX_meas : Measurable X) (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) (P.freshHistLaw t)) :
    Integrable (fun ω ↦ f (X ω)) (P.freshHistLaw t) := by
  have : IsProbabilityMeasure (P.freshHistLaw t) := h.isProbabilityMeasure_freshHistLaw t
  refine ((integrable_const (|f 0| + ‖g 0‖ ^ 2)).add (hX_sq.const_mul (L + 1))).mono'
    (hf.continuous.measurable.comp hX_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs]
  have hsand := hf.abs_sub_sub_inner_le 0 (X ω)
  rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (g 0) (X ω)
  have h1 : |f (X ω)| ≤ |f 0| + |⟪g 0, X ω⟫| + |f (X ω) - f 0 - ⟪g 0, X ω⟫| := by
    calc
      |f (X ω)| = |(f 0 + ⟪g 0, X ω⟫) + (f (X ω) - f 0 - ⟪g 0, X ω⟫)| :=
        congr_arg abs (by ring)
      _ ≤ |f 0 + ⟪g 0, X ω⟫| + |f (X ω) - f 0 - ⟪g 0, X ω⟫| := abs_add_le _ _
      _ ≤ |f 0| + |⟪g 0, X ω⟫| + |f (X ω) - f 0 - ⟪g 0, X ω⟫| := by gcongr; exact abs_add_le _ _
  have hL : 0 ≤ L := hf.nonneg
  nlinarith [sq_nonneg (‖g 0‖ - ‖X ω‖), sq_nonneg ‖X ω‖]

/-- Integrability of `P.globalObj (freshSGD P η t ω) - P.globalObj xStar`. -/
theorem integrable_globalObj_freshSGD_sub (h : InProblemClassAt P H B σ xStar) (η : ℝ) (t : ℕ) :
    Integrable (fun ω ↦ P.globalObj (freshSGD P η t ω) - P.globalObj xStar) (P.freshHistLaw t) := by
  have : IsProbabilityMeasure (P.freshHistLaw t) := h.isProbabilityMeasure_freshHistLaw t
  exact (h.integrable_comp_freshHistLaw_of_hasLipschitzGrad h.hasLipschitzGrad_globalObj
    (h.measurable_freshSGD η t) (h.integrable_norm_freshSGD_sq η t)).sub (integrable_const _)

/-- Integrability of `P.globalObj (freshSGDOutput P N η ω) - P.globalObj xStar`. -/
theorem integrable_globalObj_freshSGDOutput_sub (h : InProblemClassAt P H B σ xStar) (N : ℕ)
    (η : ℝ) :
    Integrable (fun ω ↦ P.globalObj (freshSGDOutput P N η ω) - P.globalObj xStar)
      (P.freshHistLaw N) := by
  have : IsProbabilityMeasure (P.freshHistLaw N) := h.isProbabilityMeasure_freshHistLaw N
  exact (h.integrable_comp_freshHistLaw_of_hasLipschitzGrad h.hasLipschitzGrad_globalObj
    (h.measurable_freshSGDOutput N η) (h.integrable_norm_freshSGDOutput_sq N η)).sub
    (integrable_const _)

end InProblemClassAt

end FreshLawsAndAlgorithm

/-! ### 3. Section 5 Upper Bound & Small-Stepsize `(H / 2) B^2` Cap -/

section FreshSGDUpperBounds

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- One-step expected squared-distance descent for fresh-sample SGD. -/
theorem freshSGD_step_descent {P : ProblemInstance M d 𝒵} {Hhat B σ ζStar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (h : InProblemClassAt P Hhat B σ xStar)
    (hζ : HasOptHeterogeneity P xStar ζStar) {η : ℝ} (hη : 0 ≤ η) (t : ℕ) :
    ∫ ω', ‖freshSGD P η (t + 1) ω' - xStar‖ ^ 2 ∂(P.freshHistLaw (t + 1)) ≤
      ∫ ω, ‖freshSGD P η t ω - xStar‖ ^ 2 ∂(P.freshHistLaw t) -
        2 * η * (1 - 2 * η * Hhat) *
          (∫ ω, (P.globalObj (freshSGD P η t ω) - P.globalObj xStar) ∂(P.freshHistLaw t)) +
        η ^ 2 * (σ ^ 2 + 2 * ζStar ^ 2) := by
  have : IsProbabilityMeasure P.freshStepLaw := h.isProbabilityMeasure_freshStepLaw
  have : IsProbabilityMeasure (P.freshHistLaw t) := h.isProbabilityMeasure_freshHistLaw t
  have htower := h.integral_freshHistLaw_succ (h.integrable_norm_freshSGD_sub_sq η (t + 1) xStar)
  rw [htower.2]
  let fA : FreshHist M 𝒵 t → ℝ := fun ω ↦ ‖freshSGD P η t ω - xStar‖ ^ 2
  let fD : FreshHist M 𝒵 t → ℝ := fun ω ↦
    2 * η * (1 - 2 * η * Hhat) * (P.globalObj (freshSGD P η t ω) - P.globalObj xStar)
  let rhs : FreshHist M 𝒵 t → ℝ := fun ω ↦ (fA ω - fD ω) + η ^ 2 * (σ ^ 2 + 2 * ζStar ^ 2)
  have hfA_int := h.integrable_norm_freshSGD_sub_sq η t xStar
  have hfD_int := (h.integrable_globalObj_freshSGD_sub η t).const_mul (2 * η * (1 - 2 * η * Hhat))
  have hrhs_int : Integrable rhs (P.freshHistLaw t) :=
    (hfA_int.sub hfD_int).add (integrable_const _)
  have hcond_le : ∀ ω : FreshHist M 𝒵 t,
      ∫ p, ‖freshSGD P η (t + 1) (Fin.snoc ω p) - xStar‖ ^ 2 ∂P.freshStepLaw ≤ rhs ω := fun ω ↦ by
    let x := freshSGD P η t ω
    have hunb := h.unbiased_freshStepLaw x
    have hsec_int := h.integrable_gradLoss_norm_sq_freshStepLaw x
    have hinn_int :
        Integrable (fun p : FreshStepSample M 𝒵 ↦ 2 * η * ⟪x - xStar, P.gradLoss x p.2⟫)
          P.freshStepLaw :=
      ((innerSL ℝ (x - xStar)).integrable_comp hunb.1).const_mul (2 * η)
    have hexp : (fun p : FreshStepSample M 𝒵 ↦
        ‖freshSGD P η (t + 1) (Fin.snoc ω p) - xStar‖ ^ 2) =
        fun p ↦ (‖x - xStar‖ ^ 2 - 2 * η * ⟪x - xStar, P.gradLoss x p.2⟫) +
          η ^ 2 * ‖P.gradLoss x p.2‖ ^ 2 := by
      ext p
      rw [freshSGD_snoc, show x - η • P.gradLoss x p.2 - xStar =
        (x - xStar) - η • P.gradLoss x p.2 by abel, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg hη, mul_pow, real_inner_smul_right]
      ring
    have h1 := integral_add (f := fun p ↦ ‖x - xStar‖ ^ 2 - 2 * η * ⟪x - xStar, P.gradLoss x p.2⟫)
      ((integrable_const _).sub hinn_int) (hsec_int.const_mul (η ^ 2))
    have h2 := integral_sub (integrable_const (‖x - xStar‖ ^ 2)) hinn_int
    rw [hexp, h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_inner_const_left (x - xStar) hunb.1, hunb.2, integral_const_mul]
    have hconv : P.globalObj x - P.globalObj xStar ≤ ⟪x - xStar, P.globalGrad x⟫ := by
      have hc := h.convexOn_globalObj.add_inner_le_of_hasFDerivAt
        (h.hasLipschitzGrad_globalObj.hasFDerivAt x) xStar
      rw [real_inner_comm, show xStar - x = -(x - xStar) by abel, inner_neg_left] at hc
      linarith
    have hsec := h.second_moment_freshStepLaw_le hζ x
    dsimp only [rhs, fA, fD, x]
    nlinarith [sq_nonneg η]
  refine (integral_mono htower.1 hrhs_int hcond_le).trans_eq ?_
  have h1 := integral_add (f := fun ω ↦ fA ω - fD ω) (hfA_int.sub hfD_int)
    (integrable_const (η ^ 2 * (σ ^ 2 + 2 * ζStar ^ 2)))
  have h2 := integral_sub hfA_int hfD_int
  dsimp only [rhs]
  rw [h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul]

/-- **Fixed-stepsize upper bound for Fresh-Sample SGD** (`0 < η`, `η * Hhat ≤ 1 / 4`, `0 < N`). -/
theorem freshSGDOutput_subopt_le_of_stepsize {P : ProblemInstance M d 𝒵}
    {H Hhat B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar)
    {N : ℕ} (hN : 0 < N) {η : ℝ} (hη : 0 < η) (hηH : η * Hhat ≤ 1 / 4) :
    ∫ ω, (P.globalObj (freshSGDOutput P N η ω) - P.globalObj xStar) ∂(P.freshHistLaw N) ≤
      B ^ 2 / (η * N) + η * (σ ^ 2 + 2 * ζStar ^ 2) := by
  have hP := h.inProblemClassAt
  have hζ := h.hasOptHeterogeneity
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let dSeq : ℕ → ℝ := fun t ↦
    ∫ ω, (P.globalObj (freshSGD P η t ω) - P.globalObj xStar) ∂(P.freshHistLaw t)
  let aSeq : ℕ → ℝ := fun t ↦ ∫ ω, ‖freshSGD P η t ω - xStar‖ ^ 2 ∂(P.freshHistLaw t)
  have hstep : ∀ t : ℕ, η * dSeq t ≤ aSeq t - aSeq (t + 1) + η ^ 2 * (σ ^ 2 + 2 * ζStar ^ 2) :=
    fun t ↦ by
      have hd := freshSGD_step_descent hP hζ hη.le t
      have hd0 : 0 ≤ dSeq t := integral_nonneg fun ω ↦ hP.sub_globalObj_xStar_nonneg _
      have hmul := mul_le_mul_of_nonneg_right (by nlinarith : η ≤ 2 * η * (1 - 2 * η * Hhat)) hd0
      dsimp only [dSeq, aSeq] at hmul ⊢; linarith
  have hsum : η * ∑ t ∈ Finset.range N, dSeq t ≤
      aSeq 0 - aSeq N + (N : ℝ) * (η ^ 2 * (σ ^ 2 + 2 * ζStar ^ 2)) := by
    rw [Finset.mul_sum]
    have htel : ∑ t ∈ Finset.range N, (aSeq t - aSeq (t + 1)) = aSeq 0 - aSeq N := by
      simpa only [sub_eq_add_neg] using Finset.sum_range_sub' aSeq N
    calc
      ∑ t ∈ Finset.range N, η * dSeq t
        ≤ ∑ t ∈ Finset.range N, (aSeq t - aSeq (t + 1) + η ^ 2 * (σ ^ 2 + 2 * ζStar ^ 2)) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = aSeq 0 - aSeq N + (N : ℝ) * (η ^ 2 * (σ ^ 2 + 2 * ζStar ^ 2)) := by
          rw [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ha0 : aSeq 0 ≤ B ^ 2 := by
    have : IsProbabilityMeasure (P.freshHistLaw 0) := hP.isProbabilityMeasure_freshHistLaw 0
    have heq : aSeq 0 = ‖xStar‖ ^ 2 := by simp [aSeq, probReal_univ]
    exact heq ▸ pow_le_pow_left₀ (norm_nonneg xStar) hP.norm_xStar_le 2
  have haN : 0 ≤ aSeq N := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : ∀ k : Fin N, Integrable (fun ω : FreshHist M 𝒵 N ↦
      P.globalObj (freshSGD P η k.1 (freshHistPrefix k.2.le ω)) - P.globalObj xStar)
      (P.freshHistLaw N) :=
    fun k ↦ hP.integrable_comp_freshHistPrefix k.2.le
      (hP.integrable_globalObj_freshSGD_sub η k.1)
  have hjensen : ∫ ω, (P.globalObj (freshSGDOutput P N η ω) - P.globalObj xStar)
      ∂(P.freshHistLaw N) ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, dSeq t := by
    have havg_int : Integrable (fun ω : FreshHist M 𝒵 N ↦ finAvg (fun k : Fin N ↦
        P.globalObj (freshSGD P η k.1 (freshHistPrefix k.2.le ω)) - P.globalObj xStar))
        (P.freshHistLaw N) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum Finset.univ fun k _ ↦ hsub_int k).const_mul _
    calc
      ∫ ω, (P.globalObj (freshSGDOutput P N η ω) - P.globalObj xStar) ∂(P.freshHistLaw N)
        ≤ ∫ ω, finAvg (fun k : Fin N ↦
            P.globalObj (freshSGD P η k.1 (freshHistPrefix k.2.le ω)) - P.globalObj xStar)
            ∂(P.freshHistLaw N) :=
          integral_mono (hP.integrable_globalObj_freshSGDOutput_sub N η) havg_int fun ω ↦ by
            rw [freshSGDOutput_def, finAvg_sub, finAvg_const]
            linarith [convexOn_map_finAvgVec_le hP.convexOn_globalObj
              (fun k : Fin N ↦ freshSGD P η k.1 (freshHistPrefix k.2.le ω))]
      _ = (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, dSeq t := by
          simp only [finAvg_def, Fintype.card_fin]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hsub_int k,
            ← Fin.sum_univ_eq_sum_range dSeq N]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact hP.integral_comp_freshHistPrefix k.2.le
            (hP.integrable_globalObj_freshSGD_sub η k.1).aestronglyMeasurable
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine hjensen.trans (sub_nonneg.mp ?_)
  have h1 : η * ∑ t ∈ Finset.range N, dSeq t ≤
      B ^ 2 + (N : ℝ) * (η ^ 2 * (σ ^ 2 + 2 * ζStar ^ 2)) := by linarith
  have h2 : (η * N) * (B ^ 2 / (η * N) + η * (σ ^ 2 + 2 * ζStar ^ 2) -
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, dSeq t) =
      B ^ 2 + (N : ℝ) * (η ^ 2 * (σ ^ 2 + 2 * ζStar ^ 2)) -
        η * ∑ t ∈ Finset.range N, dSeq t := by
    field_simp [hη.ne', hN_pos.ne']
  exact nonneg_of_mul_nonneg_right (by linarith) (mul_pos hη hN_pos)

/-- Explicit positive tuned stepsize for Fresh-Sample SGD. -/
def freshSGDTunedStepsize (Hhat B σ ζStar : ℝ) (N : ℕ) : ℝ :=
  if 4 * Hhat + (σ + ζStar) * Real.sqrt N / B ≤ 0 then 1
  else (4 * Hhat + (σ + ζStar) * Real.sqrt N / B)⁻¹

/-- Definitional formula for `freshSGDTunedStepsize`. -/
theorem freshSGDTunedStepsize_def (Hhat B σ ζStar : ℝ) (N : ℕ) :
    freshSGDTunedStepsize Hhat B σ ζStar N =
      if 4 * Hhat + (σ + ζStar) * Real.sqrt N / B ≤ 0 then 1
      else (4 * Hhat + (σ + ζStar) * Real.sqrt N / B)⁻¹ := by rfl

/-- Strict positivity of `freshSGDTunedStepsize`. -/
theorem freshSGDTunedStepsize_pos (Hhat B σ ζStar : ℝ) (N : ℕ) :
    0 < freshSGDTunedStepsize Hhat B σ ζStar N := by
  rw [freshSGDTunedStepsize_def]
  split_ifs with h
  · exact zero_lt_one
  · exact inv_pos.mpr (not_le.mp h)

/-- **Section 5 Known Upper Bound for Fresh-Sample SGD (`\label{eq:old_sgd_rate}`,
`neurips_2026.tex:954–958`)**: for `N = T * M` (`1 ≤ T`, `0 < B`) and every instance in
`\mathcal{P}_{\zeta_\star, \tau}^{H, \hat{H}, B, \sigma}`, tuned constant-stepsize fresh-sample SGD
satisfies `\mathbb{E}[F(\bar{x}_{TM}) - F(x^\star)] \le \frac{4 \hat{H} B^2}{TM} +
\frac{3 (\sigma + \zeta_\star) B}{\sqrt{TM}}`. -/
theorem freshSGDOutput_upper_bound {P : ProblemInstance M d 𝒵}
    {H Hhat B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar)
    {T : ℕ} (hT : 1 ≤ T) (hB : 0 < B) :
    let η := freshSGDTunedStepsize Hhat B σ ζStar (T * M)
    0 < η ∧
      ∫ ω, (P.globalObj (freshSGDOutput P (T * M) η ω) - P.globalObj xStar)
        ∂(P.freshHistLaw (T * M)) ≤
        4 * Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) +
          3 * (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ) := by
  have hP := h.inProblemClassAt
  have hHhat : 0 ≤ Hhat := hP.H_nonneg
  have hσ : 0 ≤ σ := hP.sigma_nonneg
  have hζ0 : 0 ≤ ζStar := (hasOptHeterogeneity_iff.mp h.hasOptHeterogeneity).1
  have hN : 0 < T * M := Nat.mul_pos (by omega) hP.M_pos
  have hN_real : (0 : ℝ) < ((T * M : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt ((T * M : ℕ) : ℝ) := Real.sqrt_pos.mpr hN_real
  let η := freshSGDTunedStepsize Hhat B σ ζStar (T * M)
  have hη_pos : 0 < η := freshSGDTunedStepsize_pos Hhat B σ ζStar (T * M)
  refine ⟨hη_pos, ?_⟩
  set D := 4 * Hhat + (σ + ζStar) * Real.sqrt ((T * M : ℕ) : ℝ) / B
  by_cases hD : D ≤ 0
  · have hH0 : Hhat = 0 := by
      have : 0 ≤ (σ + ζStar) * Real.sqrt ((T * M : ℕ) : ℝ) / B := by positivity
      linarith
    have hconst : ∀ x, P.globalObj x = P.globalObj xStar := fun x ↦ by
      have hlip := hP.hasLipschitzGrad_globalObj.sub_le_half_mul_norm_sub_sq_of_isMin hP.isMinOn x
      rw [hH0, zero_div, zero_mul] at hlip
      linarith [hP.sub_globalObj_xStar_nonneg x]
    simp only [hconst, sub_self, integral_zero]
    positivity
  · have hD_pos : 0 < D := not_le.mp hD
    have hη_eq : η = D⁻¹ := by
      dsimp only [η]
      rw [freshSGDTunedStepsize_def]
      split_ifs with h'
      · exact absurd h' hD
      · rfl
    have hηH : η * Hhat ≤ 1 / 4 := by
      rw [hη_eq, inv_mul_le_iff₀ hD_pos]
      have : 0 ≤ (σ + ζStar) * Real.sqrt ((T * M : ℕ) : ℝ) / B := by positivity
      dsimp only [D]; linarith
    have hbase := freshSGDOutput_subopt_le_of_stepsize h hN hη_pos hηH
    have hterm1 : B ^ 2 / (η * ((T * M : ℕ) : ℝ)) =
        4 * Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) +
          (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ) := by
      rw [hη_eq]; dsimp only [D]
      have hsq := Real.mul_self_sqrt hN_real.le
      field_simp [hD_pos.ne', hN_real.ne', hB.ne', hsqrtN_pos.ne']
      nlinarith [hsq]
    have hterm2 : η * (σ ^ 2 + 2 * ζStar ^ 2) ≤
        2 * (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ) := by
      by_cases hσζ : σ + ζStar = 0
      · have hσ0 : σ = 0 := by linarith
        have hζ0' : ζStar = 0 := by linarith
        simp [hσ0, hζ0']
      · have hσζ_pos : 0 < σ + ζStar := lt_of_le_of_ne (add_nonneg hσ hζ0) (Ne.symm hσζ)
        have hη_le : η ≤ B / ((σ + ζStar) * Real.sqrt ((T * M : ℕ) : ℝ)) := by
          rw [hη_eq, inv_le_comm₀ hD_pos (by positivity), inv_div]
          dsimp only [D]; linarith
        calc
          η * (σ ^ 2 + 2 * ζStar ^ 2)
            ≤ (B / ((σ + ζStar) * Real.sqrt ((T * M : ℕ) : ℝ))) * (2 * (σ + ζStar) ^ 2) :=
              mul_le_mul hη_le (by nlinarith) (by positivity) (by positivity)
          _ = 2 * (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ) := by
              field_simp [hσζ_pos.ne', hsqrtN_pos.ne']
    have hsum : (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ) +
        2 * (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ) =
        3 * (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ) := by ring
    change ∫ ω, (P.globalObj (freshSGDOutput P (T * M) η ω) - P.globalObj xStar)
        ∂(P.freshHistLaw (T * M)) ≤
      4 * Hhat * B ^ 2 / ((T * M : ℕ) : ℝ) +
        3 * (σ + ζStar) * B / Real.sqrt ((T * M : ℕ) : ℝ)
    linarith [hbase, hterm1, hterm2, hsum]

private theorem exists_freshSGD_norm_sq_le_mul_eta_sq {P : ProblemInstance M d 𝒵}
    {Hhat B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InProblemClassAt P Hhat B σ xStar) :
    ∀ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 →
      ∫ ω, ‖freshSGD P η t ω‖ ^ 2 ∂(P.freshHistLaw t) ≤ C * η ^ 2
  | 0 => by
    have : IsProbabilityMeasure (P.freshHistLaw 0) := h.isProbabilityMeasure_freshHistLaw 0
    exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | t + 1 => by
    obtain ⟨Ct, hCt0, hCt⟩ := exists_freshSGD_norm_sq_le_mul_eta_sq h t
    have : IsProbabilityMeasure (P.freshHistLaw t) := h.isProbabilityMeasure_freshHistLaw t
    let g0 := finAvg (fun m : Fin M ↦ ‖P.gradF m 0‖ ^ 2)
    have hg0 : 0 ≤ g0 := finAvg_nonneg fun _ ↦ sq_nonneg _
    refine ⟨(2 + 4 * Hhat ^ 2) * Ct + (4 * g0 + 2 * σ ^ 2), by positivity, fun {η} hη0 hη1 ↦ ?_⟩
    have htower := h.integral_freshHistLaw_succ (h.integrable_norm_freshSGD_sq η (t + 1))
    rw [htower.2]
    let fX : FreshHist M 𝒵 t → ℝ := fun ω ↦ (2 + 4 * Hhat ^ 2) * ‖freshSGD P η t ω‖ ^ 2
    let c₀ : ℝ := η ^ 2 * (4 * g0 + 2 * σ ^ 2)
    have hfX_int : Integrable fX (P.freshHistLaw t) :=
      (h.integrable_norm_freshSGD_sq η t).const_mul (2 + 4 * Hhat ^ 2)
    have hrhs_int : Integrable (fun ω ↦ fX ω + c₀) (P.freshHistLaw t) :=
      hfX_int.add (integrable_const c₀)
    have hcond_le : ∀ ω : FreshHist M 𝒵 t,
        ∫ p, ‖freshSGD P η (t + 1) (Fin.snoc ω p)‖ ^ 2 ∂P.freshStepLaw ≤ fX ω + c₀ := fun ω ↦ by
      have hc := (h.cond_norm_freshSGD_snoc_le η (freshSGD P η t ω)).2
      have hη_sq : η ^ 2 * Hhat ^ 2 ≤ Hhat ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg Hhat) (by nlinarith)
      have hcoef : (2 + 4 * η ^ 2 * Hhat ^ 2) * ‖freshSGD P η t ω‖ ^ 2 ≤ fX ω :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      simpa only [freshSGD_snoc] using hc.trans (by dsimp only [c₀, g0]; linarith)
    have hint_le := integral_mono htower.1 hrhs_int hcond_le
    rw [integral_add hfX_int (integrable_const c₀),
      integral_const, probReal_univ, one_smul] at hint_le
    dsimp only [fX, c₀] at hint_le
    rw [integral_const_mul] at hint_le
    have hih := mul_le_mul_of_nonneg_left (hCt hη0 hη1) (by positivity : 0 ≤ 2 + 4 * Hhat ^ 2)
    linarith

/-- **Small-stepsize `(H / 2) * B ^ 2` upper cap (`ε`-form)**: for **every** instance `P` in
`\mathcal{P}_{\zeta_\star, \tau}^{H, \hat{H}, B, \sigma}`, every `N : ℕ`, and every `ε > 0`, there
exists `η > 0` such that
`\mathbb{E}[F(\bar{x}_N(\eta)) - F(x^\star)] < \frac{H}{2} B^2 + \varepsilon`. -/
theorem exists_pos_stepsize_freshSGD_lt_half_H_B_sq_add {P : ProblemInstance M d 𝒵}
    {H Hhat B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∫ ω, (P.globalObj (freshSGDOutput P N η ω) - P.globalObj xStar)
      ∂(P.freshHistLaw N) < (H / 2) * B ^ 2 + ε := by
  have hP := h.inProblemClassAt
  have hGlob := h.hasLipschitzGrad_globalObj_H
  have hH0 : 0 ≤ H := hGlob.nonneg
  have : IsProbabilityMeasure (P.freshHistLaw N) := hP.isProbabilityMeasure_freshHistLaw N
  have hF0 : P.globalObj 0 - P.globalObj xStar ≤ (H / 2) * B ^ 2 := by
    have h1 := hGlob.sub_le_half_mul_norm_sub_sq_of_isMin hP.isMinOn 0
    rw [zero_sub, norm_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg xStar) hP.norm_xStar_le 2) (by positivity))
  choose Cfn hCfn0 hCfn using fun k : Fin N ↦ exists_freshSGD_norm_sq_le_mul_eta_sq hP k.1
  let C := finAvg Cfn
  have hC0 : 0 ≤ C := finAvg_nonneg hCfn0
  have hC : ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 →
      ∫ ω, ‖freshSGDOutput P N η ω‖ ^ 2 ∂(P.freshHistLaw N) ≤ C * η ^ 2 := fun {η} hη0 hη1 ↦ by
    have hsub_int : ∀ k : Fin N, Integrable
        (fun ω : FreshHist M 𝒵 N ↦ ‖freshSGD P η k.1 (freshHistPrefix k.2.le ω)‖ ^ 2)
        (P.freshHistLaw N) :=
      fun k ↦ hP.integrable_comp_freshHistPrefix k.2.le
        (hP.integrable_norm_freshSGD_sq η k.1)
    have havg_int : Integrable (fun ω : FreshHist M 𝒵 N ↦
        finAvg (fun k : Fin N ↦ ‖freshSGD P η k.1 (freshHistPrefix k.2.le ω)‖ ^ 2))
        (P.freshHistLaw N) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum Finset.univ fun k _ ↦ hsub_int k).const_mul _
    calc
      ∫ ω, ‖freshSGDOutput P N η ω‖ ^ 2 ∂(P.freshHistLaw N)
        ≤ ∫ ω, finAvg (fun k : Fin N ↦ ‖freshSGD P η k.1 (freshHistPrefix k.2.le ω)‖ ^ 2)
            ∂(P.freshHistLaw N) :=
          integral_mono (hP.integrable_norm_freshSGDOutput_sq N η) havg_int fun ω ↦ by
            rw [freshSGDOutput_def]; exact sq_norm_finAvgVec_le _
      _ = finAvg (fun k : Fin N ↦ ∫ ω₀, ‖freshSGD P η k.1 ω₀‖ ^ 2 ∂(P.freshHistLaw k.1)) := by
          simp only [finAvg_def]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hsub_int k]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact hP.integral_comp_freshHistPrefix k.2.le
            (((hP.measurable_freshSGD η k.1).norm.pow_const 2).aestronglyMeasurable)
      _ ≤ finAvg (fun k : Fin N ↦ Cfn k * η ^ 2) := finAvg_mono fun k ↦ hCfn k hη0 hη1
      _ = C * η ^ 2 := finAvg_mul_const Cfn (η ^ 2)
  let K := (‖P.globalGrad 0‖ + 1) * Real.sqrt (C + 1) + (H / 2 + 1) * (C + 1)
  have hK_pos : 0 < K := by positivity
  let η := min 1 (ε / (2 * K))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨η, hη_pos, ?_⟩
  let X := freshSGDOutput P N η
  have hX_sq := hP.integrable_norm_freshSGDOutput_sq N η
  have hX_int : Integrable X (P.freshHistLaw N) :=
    integrable_of_integrable_norm_sq (hP.measurable_freshSGDOutput N η).aestronglyMeasurable hX_sq
  let f1 : FreshHist M 𝒵 N → ℝ := fun ω ↦ ‖P.globalGrad 0‖ * ‖X ω‖
  let f2 : FreshHist M 𝒵 N → ℝ := fun ω ↦ (H / 2) * ‖X ω‖ ^ 2
  have hf1_int : Integrable f1 (P.freshHistLaw N) := hX_int.norm.const_mul ‖P.globalGrad 0‖
  have hf2_int : Integrable f2 (P.freshHistLaw N) := hX_sq.const_mul (H / 2)
  have hconst_f1 : Integrable (fun ω ↦ (H / 2) * B ^ 2 + f1 ω) (P.freshHistLaw N) :=
    (integrable_const ((H / 2) * B ^ 2)).add hf1_int
  have hrhs_int : Integrable (fun ω ↦ ((H / 2) * B ^ 2 + f1 ω) + f2 ω) (P.freshHistLaw N) :=
    hconst_f1.add hf2_int
  have hpt : ∀ ω, P.globalObj (X ω) - P.globalObj xStar ≤
      ((H / 2) * B ^ 2 + f1 ω) + f2 ω := fun ω ↦ by
    have hd := hGlob.apply_le_add_inner_add_div_norm_sq 0 (X ω)
    rw [sub_zero] at hd
    dsimp only [f1, f2]
    linarith [real_inner_le_norm (P.globalGrad 0) (X ω)]
  have hint_le := integral_mono (hP.integrable_globalObj_freshSGDOutput_sub N η) hrhs_int hpt
  rw [integral_add hconst_f1 hf2_int,
    integral_add (integrable_const ((H / 2) * B ^ 2)) hf1_int,
    integral_const, probReal_univ, one_smul] at hint_le
  dsimp only [f1, f2] at hint_le
  rw [integral_const_mul, integral_const_mul] at hint_le
  have hsq_le : ∫ ω, ‖X ω‖ ^ 2 ∂(P.freshHistLaw N) ≤ (C + 1) * η ^ 2 :=
    (hC hη_pos.le (min_le_left _ _)).trans (by nlinarith)
  have hnorm_le : ∫ ω, ‖X ω‖ ∂(P.freshHistLaw N) ≤ Real.sqrt (C + 1) * η := by
    have hconv : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) := Even.convexOn_pow (by decide)
    have hj := ConvexOn.map_integral_le hconv
      (continuous_pow 2).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hX_int.norm hX_sq
    refine le_of_sq_le_sq (hj.trans (hsq_le.trans_eq ?_)) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : ‖P.globalGrad 0‖ * (∫ ω, ‖X ω‖ ∂(P.freshHistLaw N)) ≤
      (‖P.globalGrad 0‖ + 1) * Real.sqrt (C + 1) * η := by
    have := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg (P.globalGrad 0))
    nlinarith [Real.sqrt_nonneg (C + 1)]
  have h2 : (H / 2) * (∫ ω, ‖X ω‖ ^ 2 ∂(P.freshHistLaw N)) ≤ (H / 2 + 1) * (C + 1) * η := by
    have hη_sq_le_η : η ^ 2 ≤ η := by nlinarith [min_le_left 1 (ε / (2 * K))]
    have hsq1 : ∫ ω, ‖X ω‖ ^ 2 ∂(P.freshHistLaw N) ≤ (C + 1) * η :=
      hsq_le.trans (mul_le_mul_of_nonneg_left hη_sq_le_η (by positivity))
    have hm := mul_le_mul_of_nonneg_left hsq1 (by positivity : 0 ≤ H / 2)
    have hcoef : (H / 2) * ((C + 1) * η) ≤ (H / 2 + 1) * (C + 1) * η :=
      (mul_le_mul_of_nonneg_right (by linarith : H / 2 ≤ H / 2 + 1)
        (by positivity : 0 ≤ (C + 1) * η)).trans_eq (by ring)
    exact hm.trans hcoef
  have hKη : K * η ≤ ε / 2 := by
    calc
      K * η ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
      _ = ε / 2 := by field_simp [hK_pos.ne']
  dsimp only [K] at hKη
  linarith

/-- Nonnegativity (`BddBelow` witness at `0`) of the expected suboptimality over `η ∈ Ioi (0 : ℝ)`.
-/
theorem bddBelow_freshSGDOutput_subopt {P : ProblemInstance M d 𝒵}
    {H Hhat B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar) (N : ℕ) :
    BddBelow (Set.range fun η : Ioi (0 : ℝ) ↦
      ∫ ω, (P.globalObj (freshSGDOutput P N η.1 ω) - P.globalObj xStar) ∂(P.freshHistLaw N)) :=
  ⟨0, by rintro _ ⟨η, rfl⟩; exact integral_nonneg fun ω ↦
    h.inProblemClassAt.sub_globalObj_xStar_nonneg (freshSGDOutput P N η.1 ω)⟩

/-- **Universal `(H / 2) * B ^ 2` infimum cap**: for **every** instance `P` in
`\mathcal{P}_{\zeta_\star, \tau}^{H, \hat{H}, B, \sigma}` and every horizon `N`,
`\inf_{\eta > 0} \mathbb{E}[F(\bar{x}_N(\eta)) - F(x^\star)] \le \frac{H}{2} B^2`. -/
theorem inf_stepsize_freshSGD_le_half_H_B_sq {P : ProblemInstance M d 𝒵}
    {H Hhat B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InHeteroSmoothClassAt P H Hhat B σ ζStar τ xStar) (N : ℕ) :
    (⨅ η : Ioi (0 : ℝ),
      ∫ ω, (P.globalObj (freshSGDOutput P N η.1 ω) - P.globalObj xStar) ∂(P.freshHistLaw N)) ≤
      (H / 2) * B ^ 2 := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨η, hη, hlt⟩ := exists_pos_stepsize_freshSGD_lt_half_H_B_sq_add h N hε
  exact (ciInf_le (bddBelow_freshSGDOutput_subopt h N) ⟨η, hη⟩).trans_lt hlt

end FreshSGDUpperBounds

end Papers.arxiv_2607_14731

end
