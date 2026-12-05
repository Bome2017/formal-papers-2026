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

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Analysis.SpecialFunctions.Artanh
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/-!
# Entropy-Regularized MDP Carriers, Squashing Bijection, and Relative Entropy

Core space, measure, bijection, entropy, and infinite-horizon entropy-regularized Markov Decision
Process definitions for *An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`).

## Main declarations

* `Papers.arxiv_2609_35466.ActionBox`, `Papers.arxiv_2609_35466.ActionSpace`,
  `Papers.arxiv_2609_35466.actionLebesgue`: the open cube $A = (-1, 1)^M \subset \mathbb{R}^M$
  and normalized Lebesgue probability measure $\Lambda = 2^{-M} \Lambda_{\mathbb{R}^M}|_A$.
* `Papers.arxiv_2609_35466.vecTanh`, `Papers.arxiv_2609_35466.vecArtanh`,
  `Papers.arxiv_2609_35466.vecTanhHomeomorph`, `Papers.arxiv_2609_35466.vecTanhMeasurableEquiv`:
  componentwise $\tanh : \mathbb{R}^M \to A$ homeomorphism and measurable equivalence.
* `Papers.arxiv_2609_35466.integral_pushforward_bounded`,
  `Papers.arxiv_2609_35466.klDiv_map_measurableEquiv`,
  `klDiv_map_of_measurable_bijective`: push-forward expectation formula and Dupuis–Ellis
  bijection invariance of relative entropy.
* `Papers.arxiv_2609_35466.extActionEntropy`, `Papers.arxiv_2609_35466.actionEntropy`,
  `Papers.arxiv_2609_35466.abs_integral_sub_le_norm_mul_tvDist`,
  `Papers.arxiv_2609_35466.abs_integral_sub_le_norm_mul_sqrt_two_klDiv`: action entropy relative
  to $\Lambda$ and Pinsker's inequality in bounded-measurable integral form.
* `Papers.arxiv_2609_35466.EntropyRegMDP`, `Papers.arxiv_2609_35466.stateKernel`,
  `Papers.arxiv_2609_35466.iterStateKernel`, `Papers.arxiv_2609_35466.occKernel`,
  `Papers.arxiv_2609_35466.occMeasure`, `Papers.arxiv_2609_35466.mdpTrajMeasure`,
  `Papers.arxiv_2609_35466.extValueFn`, `Papers.arxiv_2609_35466.valueFn`,
  `Papers.arxiv_2609_35466.expectedValue`, `Papers.arxiv_2609_35466.optExtExpectedValue`,
  `Papers.arxiv_2609_35466.qValueFn`, `Papers.arxiv_2609_35466.advantageFn`: entropy-regularized
  MDP dynamics, infinite-horizon Ionescu–Tulcea trajectory value function, state-occupancy
  measures, $Q$-function, and advantage function.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 4.
  * Section 6.
  * Appendix A & B.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Action space $A = (-1, 1)^M$, normalized Lebesgue measure $\Lambda$, and $\tanh$ squash -/

/-- The open hypercube $(-1, 1)^M \subset \mathbb{R}^M$ in `EuclideanSpace ℝ (Fin M)`. -/
def ActionBox (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) :=
  {a | ∀ i : Fin M, a.ofLp i ∈ Ioo (-1 : ℝ) 1}

lemma mem_actionBox_iff {M : ℕ} {a : EuclideanSpace ℝ (Fin M)} :
    a ∈ ActionBox M ↔ ∀ i : Fin M, a.ofLp i ∈ Ioo (-1 : ℝ) 1 := by rfl

/-- `ActionBox M` is an open subset of `EuclideanSpace ℝ (Fin M)`. -/
theorem isOpen_actionBox (M : ℕ) : IsOpen (ActionBox M) := by
  have heq : ActionBox M =
      ⋂ i : Fin M, (fun a : EuclideanSpace ℝ (Fin M) ↦ a.ofLp i) ⁻¹' Ioo (-1) 1 := by
    ext a; simp [ActionBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

/-- `ActionBox M` is Borel measurable in `EuclideanSpace ℝ (Fin M)`. -/
theorem measurableSet_actionBox (M : ℕ) : MeasurableSet (ActionBox M) :=
  (isOpen_actionBox M).measurableSet

/-- The continuous action space $A = (-1, 1)^M$ equipped with its subspace topology and Borel
$\sigma$-algebra. -/
abbrev ActionSpace (M : ℕ) : Type := ↥(ActionBox M)

/-- Zero vector in `ActionSpace M`. -/
def actionZero (M : ℕ) : ActionSpace M :=
  ⟨0, fun _ ↦ by simp⟩

instance instNonemptyActionSpace (M : ℕ) : Nonempty (ActionSpace M) :=
  ⟨actionZero M⟩

instance instPolishSpaceActionSpace (M : ℕ) : PolishSpace (ActionSpace M) :=
  (isOpen_actionBox M).polishSpace

/-- Strict coordinate bound $|a_i| < 1$ for every $a \in A$. -/
theorem abs_coord_lt_one {M : ℕ} (a : ActionSpace M) (i : Fin M) : |a.1.ofLp i| < 1 :=
  abs_lt.mpr (a.2 i)

/-- Strict positivity $0 < 1 - a_i^2$ for every $a \in A$. -/
theorem one_sub_coord_sq_pos {M : ℕ} (a : ActionSpace M) (i : Fin M) :
    0 < 1 - (a.1.ofLp i) ^ 2 := by
  have h := a.2 i
  nlinarith [h.1, h.2]

/-- Upper bound $1 - a_i^2 \le 1$ for every $a \in A$. -/
theorem one_sub_coord_sq_le_one {M : ℕ} (a : ActionSpace M) (i : Fin M) :
    1 - (a.1.ofLp i) ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg (a.1.ofLp i)]

private lemma volume_actionBox (M : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin M))) (ActionBox M) = (2 : ℝ≥0∞) ^ M := by
  have hpres := PiLp.volume_preserving_ofLp (ι := Fin M)
  have hpre : (@WithLp.ofLp 2 (Fin M → ℝ)) ⁻¹' (Set.pi univ fun _ : Fin M ↦ Ioo (-1 : ℝ) 1) =
      ActionBox M := by
    ext a; simp [ActionBox]
  rw [← hpre,
    hpres.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Ioo, show (1 : ℝ) - (-1) = 2 by ring, ENNReal.ofReal_ofNat,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Normalized Lebesgue measure $\Lambda(B) = 2^{-M} \Lambda_{\mathbb{R}^M}(B)$ on
$A = (-1, 1)^M$. -/
def actionLebesgue (M : ℕ) : Measure (ActionSpace M) :=
  ((2 : ℝ≥0∞)⁻¹ ^ M) • Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin M)))

theorem actionLebesgue_def (M : ℕ) :
    actionLebesgue M =
      ((2 : ℝ≥0∞)⁻¹ ^ M) •
        Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin M))) := by rfl

/-- Evaluation of `actionLebesgue M` on a Borel subset $B \subseteq A$. -/
theorem actionLebesgue_apply {M : ℕ} {B : Set (ActionSpace M)} (hB : MeasurableSet B) :
    actionLebesgue M B =
      ((2 : ℝ≥0∞)⁻¹ ^ M) *
        (volume : Measure (EuclideanSpace ℝ (Fin M))) (Subtype.val '' B) := by
  rw [actionLebesgue_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun s hs ↦ MeasurableSet.subtype_image (measurableSet_actionBox M) hs) _ hB]

/-- Normalized Lebesgue measure $\Lambda$ on $A = (-1, 1)^M$ is a probability measure. -/
instance instIsProbabilityMeasureActionLebesgue (M : ℕ) :
    IsProbabilityMeasure (actionLebesgue M) where
  measure_univ := by
    rw [actionLebesgue_apply MeasurableSet.univ, Subtype.coe_image_univ, volume_actionBox]
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_pow]

/-- Componentwise $\tanh$ map on `EuclideanSpace ℝ (Fin M)`. -/
def vecTanhVal {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun i ↦ Real.tanh (u.ofLp i)

@[simp]
theorem vecTanhVal_ofLp {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    (vecTanhVal u).ofLp i = Real.tanh (u.ofLp i) := by rfl

theorem vecTanhVal_mem_actionBox {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) :
    vecTanhVal u ∈ ActionBox M :=
  fun i ↦ abs_lt.mp (Real.abs_tanh_lt_one (u.ofLp i))

/-- Componentwise $\tanh : \mathbb{R}^M \to A = (-1, 1)^M$. -/
def vecTanh {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) : ActionSpace M :=
  ⟨vecTanhVal u, vecTanhVal_mem_actionBox u⟩

@[simp]
theorem coe_vecTanh {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) :
    (vecTanh u : EuclideanSpace ℝ (Fin M)) = vecTanhVal u := by rfl

theorem vecTanh_coord {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    (vecTanh u).1.ofLp i = Real.tanh (u.ofLp i) := by rfl

/-- Componentwise inverse hyperbolic tangent $\tanh^{-1} : A \to \mathbb{R}^M$. -/
def vecArtanh {M : ℕ} (a : ActionSpace M) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun i ↦ Real.artanh (a.1.ofLp i)

@[simp]
theorem vecArtanh_ofLp {M : ℕ} (a : ActionSpace M) (i : Fin M) :
    (vecArtanh a).ofLp i = Real.artanh (a.1.ofLp i) := by rfl

@[simp]
theorem vecArtanh_vecTanh {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) :
    vecArtanh (vecTanh u) = u := by
  ext i
  exact Real.artanh_tanh (u.ofLp i)

@[simp]
theorem vecTanh_vecArtanh {M : ℕ} (a : ActionSpace M) :
    vecTanh (vecArtanh a) = a := by
  apply Subtype.ext
  ext i
  exact Real.tanh_artanh (a.2 i)

/-- Continuity of `vecTanhVal`. -/
@[fun_prop]
theorem continuous_vecTanhVal (M : ℕ) :
    Continuous (vecTanhVal : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ Real.continuous_tanh.comp (PiLp.continuous_apply 2 _ i))

/-- Smoothness (`C^∞`) of `vecTanhVal`. -/
theorem contDiff_vecTanhVal (M : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (vecTanhVal : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) := by
  have heq : (vecTanhVal : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin M ↦ ℝ).symm ∘
        (fun u : EuclideanSpace ℝ (Fin M) ↦ fun i : Fin M ↦ Real.tanh (u.ofLp i)) := rfl
  rw [heq]
  refine (ContinuousLinearEquiv.contDiff _).comp (contDiff_pi.mpr fun i ↦ ?_)
  exact Real.contDiff_tanh.comp
    ((PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff)

/-- Continuity of `vecTanh`. -/
@[fun_prop]
theorem continuous_vecTanh (M : ℕ) :
    Continuous (vecTanh : EuclideanSpace ℝ (Fin M) → ActionSpace M) :=
  (continuous_vecTanhVal M).subtype_mk _

/-- Continuity of `vecArtanh`. -/
@[fun_prop]
theorem continuous_vecArtanh (M : ℕ) :
    Continuous (vecArtanh : ActionSpace M → EuclideanSpace ℝ (Fin M)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  have hcoord : Continuous fun b : ActionSpace M ↦ b.1.ofLp i :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  exact ContinuousAt.comp (f := fun b : ActionSpace M ↦ b.1.ofLp i)
    (Real.continuousAt_artanh (a.2 i)) hcoord.continuousAt

/-- Componentwise $\tanh$ as a homeomorphism $\mathbb{R}^M \simeq_t A$. -/
def vecTanhHomeomorph (M : ℕ) : EuclideanSpace ℝ (Fin M) ≃ₜ ActionSpace M where
  toFun := vecTanh
  invFun := vecArtanh
  left_inv := vecArtanh_vecTanh
  right_inv := vecTanh_vecArtanh
  continuous_toFun := continuous_vecTanh M
  continuous_invFun := continuous_vecArtanh M

/-- Componentwise $\tanh$ as a measurable equivalence $\mathbb{R}^M \simeq_m A$. -/
def vecTanhMeasurableEquiv (M : ℕ) : EuclideanSpace ℝ (Fin M) ≃ᵐ ActionSpace M :=
  (vecTanhHomeomorph M).toMeasurableEquiv

@[simp]
theorem vecTanhMeasurableEquiv_apply {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) :
    vecTanhMeasurableEquiv M u = vecTanh u := by rfl

@[simp]
theorem vecTanhMeasurableEquiv_symm_apply {M : ℕ} (a : ActionSpace M) :
    (vecTanhMeasurableEquiv M).symm a = vecArtanh a := by rfl

@[fun_prop]
theorem measurable_vecTanh (M : ℕ) :
    Measurable (vecTanh : EuclideanSpace ℝ (Fin M) → ActionSpace M) :=
  (vecTanhMeasurableEquiv M).measurable

@[fun_prop]
theorem measurable_vecArtanh (M : ℕ) :
    Measurable (vecArtanh : ActionSpace M → EuclideanSpace ℝ (Fin M)) :=
  (vecTanhMeasurableEquiv M).symm.measurable

/-! ### Push-forward measure (`def:pushforward-pullback`) and Dupuis–Ellis (`lem:dupuis-ellis`) -/

/-- Push-forward expectation identity: for any measurable map
$T : \mathbb{R}^M \to A$, measure $\nu$ on $\mathbb{R}^M$, and bounded measurable function
$f \in B_b(A)$, $\int_A f(a) \, (T_\# \nu)(da) = \int_{\mathbb{R}^M} f(T(u)) \, \nu(du)$. -/
theorem integral_pushforward_bounded {M : ℕ}
    {T : EuclideanSpace ℝ (Fin M) → ActionSpace M} (hT : Measurable T)
    (ν : Measure (EuclideanSpace ℝ (Fin M)))
    (f : BoundedBorelMap (ActionSpace M) ℝ) :
    ∫ a, f a ∂(ν.map T) = ∫ u, f (T u) ∂ν :=
  integral_map hT.aemeasurable f.measurable.aestronglyMeasurable

/-- Bijection invariance of Kullback–Leibler divergence under any measurable equivalence. -/
theorem klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : X ≃ᵐ Y) (ν η : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure η] :
    klDiv (ν.map T) (η.map T) = klDiv ν η := by
  refine le_antisymm (klDiv_map_le ν η T.measurable) ?_
  have hν : (ν.map T).map T.symm = ν := by
    rw [Measure.map_map T.symm.measurable T.measurable]; simp
  have hη : (η.map T).map T.symm = η := by
    rw [Measure.map_map T.symm.measurable T.measurable]; simp
  have : IsFiniteMeasure (ν.map T) := Measure.isFiniteMeasure_map ν T
  have : IsFiniteMeasure (η.map T) := Measure.isFiniteMeasure_map η T
  simpa only [hν, hη] using klDiv_map_le (ν.map T) (η.map T) T.symm.measurable

/-- **Dupuis–Ellis KL bijection invariance**: if
$T : \mathbb{R}^M \to A$ is a measurable bijection with measurable inverse, then for all
probability measures $\nu, \eta \in \mathcal{P}(\mathbb{R}^M)$,
$\mathrm{KL}(T_\# \nu \mid T_\# \eta) = \mathrm{KL}(\nu \mid \eta)$. -/
theorem klDiv_map_of_measurable_bijective {M : ℕ}
    {T : EuclideanSpace ℝ (Fin M) → ActionSpace M}
    {Tinv : ActionSpace M → EuclideanSpace ℝ (Fin M)}
    (hT : Measurable T) (hTinv : Measurable Tinv)
    (hLeft : Function.LeftInverse Tinv T) (hRight : Function.RightInverse Tinv T)
    (ν η : Measure (EuclideanSpace ℝ (Fin M)))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] :
    klDiv (ν.map T) (η.map T) = klDiv ν η := by
  let e : EuclideanSpace ℝ (Fin M) ≃ᵐ ActionSpace M :=
    { toFun := T
      invFun := Tinv
      left_inv := hLeft
      right_inv := hRight
      measurable_toFun := hT
      measurable_invFun := hTinv }
  exact klDiv_map_measurableEquiv e ν η

/-! ### Entropy relative to $\Lambda$ and total variation norm -/

/-- Extended-real entropy $\mathrm{H}(\nu) \in [-\infty, 0]$ of a probability measure
$\nu \in \mathcal{P}(A)$ relative to normalized Lebesgue measure $\Lambda$: equal to $-\int_A
\log \frac{d\nu}{d\Lambda}(a) \, \nu(da)$ when
$\nu \ll \Lambda$ and the log-density is integrable, and $-\infty$ otherwise. -/
def extActionEntropy {M : ℕ} (ν : Measure (ActionSpace M)) : EReal :=
  -(klDiv ν (actionLebesgue M) : EReal)

theorem extActionEntropy_def {M : ℕ} (ν : Measure (ActionSpace M)) :
    extActionEntropy ν = -(klDiv ν (actionLebesgue M) : EReal) := by rfl

/-- Real-valued entropy $\mathrm{H}(\nu) = -\mathrm{KL}(\nu \mid \Lambda)$ when finite. -/
def actionEntropy {M : ℕ} (ν : Measure (ActionSpace M)) : ℝ :=
  -(klDiv ν (actionLebesgue M)).toReal

theorem actionEntropy_def {M : ℕ} (ν : Measure (ActionSpace M)) :
    actionEntropy ν = -(klDiv ν (actionLebesgue M)).toReal := by rfl

/-- When $\mathrm{KL}(\nu \mid \Lambda) < \infty$, `extActionEntropy ν` equals
`(actionEntropy ν : EReal)`. -/
theorem extActionEntropy_eq_coe {M : ℕ} {ν : Measure (ActionSpace M)}
    (hfin : klDiv ν (actionLebesgue M) ≠ ∞) :
    extActionEntropy ν = (actionEntropy ν : EReal) := by
  rw [extActionEntropy_def, actionEntropy_def, EReal.coe_neg]
  congr 1
  conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

/-- Integral representation $\mathrm{H}(\nu) = -\int_A \log \frac{d\nu}{d\Lambda}(a) \, \nu(da)$
when $\nu \in \mathcal{P}(A)$ satisfies $\nu \ll \Lambda$. -/
theorem actionEntropy_eq_neg_integral_llr {M : ℕ} (ν : Measure (ActionSpace M))
    [IsProbabilityMeasure ν] (hac : ν ≪ actionLebesgue M) :
    actionEntropy ν = -∫ a, llr ν (actionLebesgue M) a ∂ν := by
  rw [actionEntropy_def, toReal_klDiv_of_measure_eq hac (by simp)]

/-- For every probability measure $\nu \in \mathcal{P}(A)$, $\mathrm{H}(\nu) \le 0$. -/
theorem actionEntropy_nonpos {M : ℕ} (ν : Measure (ActionSpace M)) :
    actionEntropy ν ≤ 0 :=
  neg_nonpos.mpr ENNReal.toReal_nonneg

@[simp]
theorem actionEntropy_actionLebesgue (M : ℕ) : actionEntropy (actionLebesgue M) = 0 := by
  simp [actionEntropy_def]

/-- Bounded-measurable integral inequality against total variation distance (`main_arxiv.tex`
Eq. (541)): $|\int f \, d\mu - \int f \, d\nu| \le \|f\|_{B_b} \, \mathrm{tvDist}(\mu, \nu)$. -/
theorem abs_integral_sub_le_norm_mul_tvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : BoundedBorelMap X ℝ) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ ‖f‖ * tvDist μ ν := by
  have hsm := Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := μ) (ν := ν)
  have hadd_sm : (μ + (ν - μ)).toSignedMeasure = (ν + (μ - ν)).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    exact (sub_eq_sub_iff_add_eq_add.mp hsm).trans (add_comm _ _)
  have hmeas_eq : μ + (ν - μ) = ν + (μ - ν) := by
    ext s hs
    have heval := congrArg (fun v : SignedMeasure X ↦ v s) hadd_sm
    rw [Measure.toSignedMeasure_apply_measurable hs,
      Measure.toSignedMeasure_apply_measurable hs] at heval
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ + (ν - μ)) s),
      ← ENNReal.ofReal_toReal (measure_ne_top (ν + (μ - ν)) s)]
    exact congrArg ENNReal.ofReal heval
  have hint_eq : ∫ x, f x ∂μ + ∫ x, f x ∂(ν - μ) = ∫ x, f x ∂ν + ∫ x, f x ∂(μ - ν) := by
    rw [← integral_add_measure (f.integrable μ) (f.integrable (ν - μ)), hmeas_eq,
      integral_add_measure (f.integrable ν) (f.integrable (μ - ν))]
  have hdiff : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, f x ∂(μ - ν) - ∫ x, f x ∂(ν - μ) := by
    linarith
  have hb₁ : |∫ x, f x ∂(μ - ν)| ≤ ‖f‖ * (μ - ν).real univ := by
    simpa [Real.norm_eq_abs, mul_comm] using
      norm_integral_le_of_norm_le_const (μ := μ - ν) (C := ‖f‖)
        (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
  have hb₂ : |∫ x, f x ∂(ν - μ)| ≤ ‖f‖ * (ν - μ).real univ := by
    simpa [Real.norm_eq_abs, mul_comm] using
      norm_integral_le_of_norm_le_const (μ := ν - μ) (C := ‖f‖)
        (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
  have htv : (μ - ν).real univ + (ν - μ).real univ = tvDist μ ν := by
    have hetv := MeasureTheory.etvDist_eq_posPart_univ_add_negPart_univ (μ := μ) (ν := ν)
    rw [Measure.toJordanDecomposition_toSignedMeasure_sub] at hetv
    change (μ - ν).real univ + (ν - μ).real univ = (etvDist μ ν).toReal
    rw [hetv, Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  rw [hdiff, ← htv, mul_add]
  exact (abs_sub _ _).trans (add_le_add hb₁ hb₂)

/-- Pinsker's inequality in bounded-measurable integral form (`main_arxiv.tex` Eq. (541)):
for probability measures $\mu, \nu$ with $\mathrm{KL}(\mu \mid \nu) < \infty$ and $f \in B_b(X)$,
$|\int f \, d\mu - \int f \, d\nu| \le \|f\|_{B_b} \sqrt{2 \mathrm{KL}(\mu \mid \nu)}$. -/
theorem abs_integral_sub_le_norm_mul_sqrt_two_klDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) (f : BoundedBorelMap X ℝ) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ ‖f‖ * √(2 * (klDiv μ ν).toReal) := by
  have htv_kl : tvDist μ ν ≤ √(2 * (klDiv μ ν).toReal) := by
    have hetv := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
    have hreal : (etvDist μ ν).toReal ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hkl) hetv
      simpa [ENNReal.toReal_pow, ENNReal.toReal_mul] using h1
    exact Real.le_sqrt_of_sq_le hreal
  exact (abs_integral_sub_le_norm_mul_tvDist μ ν f).trans
    (mul_le_mul_of_nonneg_left htv_kl (norm_nonneg f))

/-! ### Entropy-Regularized Markov Decision Process (`Section 4` & `Appendix B`) -/

/-- An infinite-horizon entropy-regularized Markov Decision Process $(S, A, P, c, \gamma, \tau)$
with state space $S$, action space $A = (-1, 1)^M$, transition probability kernel $P$, bounded
measurable cost $c \in B_b(S \times A)$, discount factor $\gamma \in (0, 1)$, and temperature
$\tau > 0$. -/
structure EntropyRegMDP (S : Type*) [MeasurableSpace S] (M : ℕ) where
  /-- State transition probability kernel $P \in \mathcal{P}(S \mid S \times A)$. -/
  P : Kernel (S × ActionSpace M) S
  /-- Markov property of $P$. -/
  isMarkov_P : IsMarkovKernel P
  /-- Bounded Borel cost function $c \in B_b(S \times A)$. -/
  cost : BoundedBorelMap (S × ActionSpace M) ℝ
  /-- Discount factor $\gamma \in (0, 1)$. -/
  discount : ℝ
  /-- Positivity $0 < \gamma$. -/
  discount_pos : 0 < discount
  /-- Contraction bound $\gamma < 1$. -/
  discount_lt_one : discount < 1
  /-- Entropy regularization parameter $\tau > 0$. -/
  tau : ℝ
  /-- Positivity $0 < \tau$. -/
  tau_pos : 0 < tau

instance instIsMarkovKernelEntropyRegMDP {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) : IsMarkovKernel mdp.P :=
  mdp.isMarkov_P

private def scaleKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (κ : Kernel α β) : Kernel α β where
  toFun a := c • κ a
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using
      (κ.measurable_coe hB).const_mul c

section MDPDynamics

variable {S : Type*} [MeasurableSpace S] {M : ℕ} (mdp : EntropyRegMDP S M)

/-- One-step policy-induced state transition kernel
$P_\pi(ds' \mid s) = \int_A P(ds' \mid s, a) \pi(da \mid s)$. -/
def stateKernel (π : Kernel S (ActionSpace M)) : Kernel S S :=
  mdp.P ∘ₖ (Kernel.id ×ₖ π)

theorem stateKernel_def (π : Kernel S (ActionSpace M)) :
    stateKernel mdp π = mdp.P ∘ₖ (Kernel.id ×ₖ π) := by rfl

instance instIsMarkovKernelStateKernel (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] :
    IsMarkovKernel (stateKernel mdp π) := by
  rw [stateKernel_def]; infer_instance

/-- $n$-step policy state transition kernel $P_\pi^n$, with
$P_\pi^0(ds' \mid s) = \delta_s(ds')$. -/
def iterStateKernel (π : Kernel S (ActionSpace M)) : ℕ → Kernel S S
  | 0 => Kernel.id
  | n + 1 => stateKernel mdp π ∘ₖ iterStateKernel π n

@[simp]
theorem iterStateKernel_zero (π : Kernel S (ActionSpace M)) :
    iterStateKernel mdp π 0 = Kernel.id := by rfl

@[simp]
theorem iterStateKernel_succ (π : Kernel S (ActionSpace M)) (n : ℕ) :
    iterStateKernel mdp π (n + 1) = stateKernel mdp π ∘ₖ iterStateKernel mdp π n := by rfl

instance instIsMarkovKernelIterStateKernel (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (n : ℕ) : IsMarkovKernel (iterStateKernel mdp π n) := by
  induction n with
  | zero => rw [iterStateKernel_zero]; infer_instance
  | succ n ih => rw [iterStateKernel_succ]; infer_instance

/-- Discounted state-occupancy kernel
$d^\pi(ds' \mid s) = (1 - \gamma) \sum_{n=0}^\infty \gamma^n P_\pi^n(ds' \mid s)$. -/
def occKernel (π : Kernel S (ActionSpace M)) : Kernel S S :=
  Kernel.sum fun n ↦
    scaleKernel (ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ n))
      (iterStateKernel mdp π n)

theorem occKernel_apply (π : Kernel S (ActionSpace M)) (s : S) :
    occKernel mdp π s =
      Measure.sum fun n ↦
        ENNReal.ofReal ((1 - mdp.discount) * mdp.discount ^ n) •
          iterStateKernel mdp π n s := by
  refine Measure.ext fun B hB ↦ ?_
  simp [occKernel, Kernel.sum_apply, scaleKernel, Measure.sum_apply _ hB]

instance instIsMarkovKernelOccKernel (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] :
    IsMarkovKernel (occKernel mdp π) where
  isProbabilityMeasure s := by
    constructor
    rw [occKernel_apply, Measure.sum_apply_of_countable]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hprob : ∀ n, iterStateKernel mdp π n s univ = 1 := fun _ ↦ measure_univ
    simp_rw [hprob, mul_one]
    have h1 : 0 ≤ 1 - mdp.discount := sub_nonneg.mpr mdp.discount_lt_one.le
    have hsum : HasSum (fun n : ℕ ↦ (1 - mdp.discount) * mdp.discount ^ n) 1 := by
      simpa [mul_inv_cancel₀ (sub_ne_zero.mpr mdp.discount_lt_one.ne')] using
        (hasSum_geometric_of_lt_one mdp.discount_pos.le mdp.discount_lt_one).mul_left
          (1 - mdp.discount)
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg h1 (pow_nonneg mdp.discount_pos.le n)) hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]

/-- State-occupancy probability measure $d_\rho^\pi(ds) = \int_S d^\pi(ds \mid s') \rho(ds')$. -/
def occMeasure (π : Kernel S (ActionSpace M)) (ρ : Measure S) : Measure S :=
  occKernel mdp π ∘ₘ ρ

theorem occMeasure_def (π : Kernel S (ActionSpace M)) (ρ : Measure S) :
    occMeasure mdp π ρ = occKernel mdp π ∘ₘ ρ := by rfl

instance instIsProbabilityMeasureOccMeasure (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (ρ : Measure S) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (occMeasure mdp π ρ) := by
  rw [occMeasure_def]; infer_instance

/-- One-step state-action transition kernel
$P^\pi(ds', da' \mid s, a) = P(ds' \mid s, a) \pi(da' \mid s')$. -/
def stateActionKernel (π : Kernel S (ActionSpace M)) :
    Kernel (S × ActionSpace M) (S × ActionSpace M) :=
  (Kernel.id ×ₖ π) ∘ₖ mdp.P

theorem stateActionKernel_def (π : Kernel S (ActionSpace M)) :
    stateActionKernel mdp π = (Kernel.id ×ₖ π) ∘ₖ mdp.P := by rfl

instance instIsMarkovKernelStateActionKernel (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] :
    IsMarkovKernel (stateActionKernel mdp π) := by
  rw [stateActionKernel_def]; infer_instance

/-- Infinite-horizon state-action trajectory measure $\mathbb{P}_s^\pi$ on
$(S \times A)^{\mathbb{N}}$ with $s_0 = s$, $a_n \sim \pi(\cdot \mid s_n)$, and
$s_{n+1} \sim P(\cdot \mid s_n, a_n)$, constructed via the Ionescu–Tulcea theorem
(`ProbabilityTheory.Kernel.trajMeasure`). -/
def mdpTrajMeasure (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (s : S) :
    Measure (ℕ → S × ActionSpace M) :=
  Kernel.trajMeasure (X := fun _ ↦ S × ActionSpace M) (Measure.dirac s ⊗ₘ π)
    (fun n ↦ (stateActionKernel mdp π).comap
      (fun h : Π _ : Finset.Iic n, S × ActionSpace M ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _))

theorem mdpTrajMeasure_def (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (s : S) :
    mdpTrajMeasure mdp π s =
      Kernel.trajMeasure (X := fun _ ↦ S × ActionSpace M) (Measure.dirac s ⊗ₘ π)
        (fun n ↦ (stateActionKernel mdp π).comap
          (fun h : Π _ : Finset.Iic n, S × ActionSpace M ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
          (measurable_pi_apply _)) := by rfl

instance instIsProbabilityMeasureMdpTrajMeasure (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (s : S) : IsProbabilityMeasure (mdpTrajMeasure mdp π s) := by
  rw [mdpTrajMeasure_def]; infer_instance

/-- Nonnegative shifted step cost
$c(s_n, a_n) + \|c\|_{B_b} + \tau \mathrm{KL}(\pi(\cdot \mid s_n) \mid \Lambda)$ in `ℝ≥0∞` along
a trajectory $\omega \in (S \times A)^{\mathbb{N}}$. -/
def trajShiftedStepCost (π : Kernel S (ActionSpace M)) (ω : ℕ → S × ActionSpace M) (n : ℕ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (mdp.cost (ω n) + ‖mdp.cost‖) +
    ENNReal.ofReal mdp.tau * klDiv (π (ω n).1) (actionLebesgue M)

theorem trajShiftedStepCost_def (π : Kernel S (ActionSpace M)) (ω : ℕ → S × ActionSpace M)
    (n : ℕ) :
    trajShiftedStepCost mdp π ω n =
      ENNReal.ofReal (mdp.cost (ω n) + ‖mdp.cost‖) +
        ENNReal.ofReal mdp.tau * klDiv (π (ω n).1) (actionLebesgue M) := by rfl

/-- Extended-real regularized value function $V_\tau^\pi(s) \in \mathbb{R} \cup \{+\infty\}$:
expectation under $\mathbb{P}_s^\pi$ of
$\sum_{n=0}^\infty \gamma^n (c(s_n, a_n) - \tau \mathrm{H}(\pi(\cdot \mid s_n)))$. -/
def extValueFn (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (s : S) : EReal :=
  ((∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
      ∂mdpTrajMeasure mdp π s) : EReal) -
    ((‖mdp.cost‖ / (1 - mdp.discount) : ℝ) : EReal)

theorem extValueFn_def (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (s : S) :
    extValueFn mdp π s =
      ((∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
          ∂mdpTrajMeasure mdp π s) : EReal) -
        ((‖mdp.cost‖ / (1 - mdp.discount) : ℝ) : EReal) := by rfl

/-- Extended-real integrated value
$V_\tau^\pi(\rho) = \int_S V_\tau^\pi(s) \rho(ds) \in \mathbb{R} \cup \{+\infty\}$. -/
def extExpectedValue (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (ρ : Measure S) : EReal :=
  ((∫⁻ s, ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
      ∂mdpTrajMeasure mdp π s ∂ρ) : EReal) -
    ((ρ.real univ * (‖mdp.cost‖ / (1 - mdp.discount)) : ℝ) : EReal)

theorem extExpectedValue_def (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (ρ : Measure S) :
    extExpectedValue mdp π ρ =
      ((∫⁻ s, ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (mdp.discount ^ n) * trajShiftedStepCost mdp π ω n
          ∂mdpTrajMeasure mdp π s ∂ρ) : EReal) -
        ((ρ.real univ * (‖mdp.cost‖ / (1 - mdp.discount)) : ℝ) : EReal) := by rfl

/-- Optimal value $V_\tau^*(\rho) = \inf_{\pi \in \mathcal{P}(A \mid S)} V_\tau^\pi(\rho)$. -/
def optExtExpectedValue (ρ : Measure S) : EReal :=
  ⨅ (π : Kernel S (ActionSpace M)) (_ : IsMarkovKernel π), extExpectedValue mdp π ρ

theorem optExtExpectedValue_def (ρ : Measure S) :
    optExtExpectedValue mdp ρ =
      ⨅ (π : Kernel S (ActionSpace M)) (_ : IsMarkovKernel π), extExpectedValue mdp π ρ := by rfl

/-- Real-valued regularized state value function $V_\tau^\pi(s)$ (agreeing with `extValueFn`
whenever $V_\tau^\pi(s) < +\infty$). -/
def valueFn (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (s : S) : ℝ :=
  (extValueFn mdp π s).toReal

theorem valueFn_def (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (s : S) :
    valueFn mdp π s = (extValueFn mdp π s).toReal := by rfl

/-- Real-valued integrated value function $V_\tau^\pi(\rho) = \int_S V_\tau^\pi(s) \rho(ds)$. -/
def expectedValue (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (ρ : Measure S) : ℝ :=
  ∫ s, valueFn mdp π s ∂ρ

theorem expectedValue_def (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (ρ : Measure S) :
    expectedValue mdp π ρ = ∫ s, valueFn mdp π s ∂ρ := by rfl

/-- State-action value function
$Q_\tau^\pi(s, a) = c(s, a) + \gamma \int_S V_\tau^\pi(s') P(ds' \mid s, a)$. -/
def qValueFn (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (sa : S × ActionSpace M) : ℝ :=
  mdp.cost sa + mdp.discount * ∫ s', valueFn mdp π s' ∂(mdp.P sa)

theorem qValueFn_def (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (sa : S × ActionSpace M) :
    qValueFn mdp π sa = mdp.cost sa + mdp.discount * ∫ s', valueFn mdp π s' ∂(mdp.P sa) := by rfl

/-- Advantage function
$A_\tau^\pi(s, a) = Q_\tau^\pi(s, a) +
\tau \log \frac{d\pi(\cdot \mid s)}{d\Lambda}(a) - V_\tau^\pi(s)$. -/
def advantageFn (π : Kernel S (ActionSpace M)) [IsMarkovKernel π] (sa : S × ActionSpace M) : ℝ :=
  qValueFn mdp π sa + mdp.tau * llr (π sa.1) (actionLebesgue M) sa.2 - valueFn mdp π sa.1

theorem advantageFn_def (π : Kernel S (ActionSpace M)) [IsMarkovKernel π]
    (sa : S × ActionSpace M) :
    advantageFn mdp π sa =
      qValueFn mdp π sa + mdp.tau * llr (π sa.1) (actionLebesgue M) sa.2 -
        valueFn mdp π sa.1 := by rfl

end MDPDynamics

end Papers.arxiv_2609_35466
