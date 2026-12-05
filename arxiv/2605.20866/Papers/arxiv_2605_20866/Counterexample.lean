module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Maziane, Ammar Mahran, Artavazd
   Maranjyan, Peter Richtárik, "LOSCAR-SGD: Local SGD with Communication-Computation Overlap and
   Delay-Corrected Sparse Model Averaging", arXiv:2605.20866 (v1),
   https://arxiv.org/abs/2605.20866. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2605_20866.Trajectory
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Literal `ε`-Denominator Complexity Bound

Constructs a concrete 1D pseudo-Huber + Rademacher instance ($n = d = K = M = 1$, $\zeta = 0$,
$f(x) = \sqrt{1 + x_0^2}$, $f^\star = 1$, $L = 1$, $\sigma = 1/2$, $G = 3/2$, $x^0 = 1$)
satisfying every assumption of Theorem 4.1, and disproves the literal
`ε`-denominator round-complexity claim of Corollary 4.2 (`\label{corollary:time_complexity}`,
`draft.tex:762-776` and `2203, 2210`) for every constant $c_R > 0$ and every stepsize
$0 < \eta \le 1 / (8 L H_{\max})$.

## Main declarations

- **Concrete setup**: `ceTauWorker`, `ceF`, `ceDeriv`, `ceFStar`, `ceL`, `ceX0`, `ceXInit`,
  `ceDelta`, `ceG`, `ceSigma`, `ceGConst`, `ceOmega`, `ceP`, `ceXi`, `ceMask`.
- **Verification of standing assumptions**: `ce_isWorkerTiming`, `ceP_isProbabilityMeasure`,
  `ce_isLowerBoundedBy`, `ce_isLSmooth`, `ce_areSamplesAndMasksIndep`, `ce_isRandKMaskSeq`,
  `ce_isUnbiasedGrad`, `ce_hasBoundedVariance`, `ce_hasBoundedSecondMoment`,
  `ce_joint_nonvacuity`.
- **Refutation theorems**: `literal_corollary_time_complexity_false`,
  `not_literal_corollary_time_complexity`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2605.20866v1`):
- `Corollary 4.2` (`\label{corollary:time_complexity}`, `draft.tex:762-776`, `2203`, `2210`):
  refuted in `literal_corollary_time_complexity_false` and
  `not_literal_corollary_time_complexity`.

## Formalization Notes

Documents the dropped $\varepsilon$ factor in the variance term denominator of Corollary 4.2
(see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20866

/-! ### Concrete 1D pseudo-Huber and Rademacher construction -/

/-- Homogeneous single-worker compute time $\tau_0 = 1$. -/
def ceTauWorker : Fin 1 → ℕ := fun _ ↦ 1

theorem ceTauWorker_def : ceTauWorker = fun _ : Fin 1 ↦ 1 := by
  funext i
  rw [ceTauWorker]

@[simp]
theorem ceTauWorker_apply (i : Fin 1) : ceTauWorker i = 1 := by rw [ceTauWorker]

/-- Scalar derivative $u / \sqrt{1 + u^2}$ of the 1D pseudo-Huber objective. -/
def ceDeriv (u : ℝ) : ℝ := u / Real.sqrt (1 + u ^ 2)

theorem ceDeriv_def (u : ℝ) : ceDeriv u = u / Real.sqrt (1 + u ^ 2) := by rw [ceDeriv]

/-- 1D pseudo-Huber objective $f(x) = \sqrt{1 + x_0^2}$ on `EuclideanSpace ℝ (Fin 1)`. -/
def ceF (x : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.sqrt (1 + (x 0) ^ 2)

theorem ceF_def (x : EuclideanSpace ℝ (Fin 1)) : ceF x = Real.sqrt (1 + (x 0) ^ 2) := by rw [ceF]

/-- Lower bound $f^\star = 1$ for `ceF`. -/
def ceFStar : ℝ := 1

theorem ceFStar_def : ceFStar = 1 := by rw [ceFStar]

/-- Smoothness constant $L = 1$ for `ceF`. -/
def ceL : ℝ := 1

theorem ceL_def : ceL = 1 := by rw [ceL]

/-- Initial point $x^0 = 1 \in \mathbb{R}^1$. -/
def ceX0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)

theorem ceX0_def : ceX0 = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rw [ceX0]

@[simp]
theorem ceX0_apply (j : Fin 1) : ceX0 j = 1 := by rw [ceX0_def]

/-- Initial worker model tuple $x_i^0 = x^0$. -/
def ceXInit : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ ceX0

theorem ceXInit_def : ceXInit = fun _ ↦ ceX0 := by
  funext i
  rw [ceXInit]

@[simp]
theorem ceXInit_apply (i : Fin 1) : ceXInit i = ceX0 := by rw [ceXInit]

/-- Initial optimality gap $\Delta = f(x^0) - f^\star = \sqrt{2} - 1$. -/
def ceDelta : ℝ := ceF ceX0 - ceFStar

theorem ceDelta_def : ceDelta = ceF ceX0 - ceFStar := by rw [ceDelta]

/-- Rademacher stochastic gradient oracle $g_0(x, z) = \nabla f(x) + \frac{1}{2} z e_0$. -/
def ceG (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  gradient ceF x + (1 / 2 : ℝ) • WithLp.toLp 2 (fun _ ↦ z)

theorem ceG_def (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    ceG i x z = gradient ceF x + (1 / 2 : ℝ) • WithLp.toLp 2 (fun _ ↦ z) := by rw [ceG]

/-- Bounded-variance parameter $\sigma = 1/2$. -/
def ceSigma : ℝ := 1 / 2

theorem ceSigma_def : ceSigma = 1 / 2 := by rw [ceSigma]

/-- Bounded second-moment parameter $G = 3/2$. -/
def ceGConst : ℝ := 3 / 2

theorem ceGConst_def : ceGConst = 3 / 2 := by rw [ceGConst]

/-- Product probability space $(\mathbb{N} \times \mathbb{N}) \to \mathbb{R}$ carrying i.i.d.
Rademacher coordinates. -/
abbrev ceOmega : Type := (ℕ × ℕ) → ℝ

/-- Infinite product of Rademacher laws on `ceOmega`. -/
def ceP : Measure ceOmega :=
  Measure.infinitePi (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure)

theorem ceP_def :
    ceP = Measure.infinitePi (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure) := by
  rw [ceP]

private def ceSgn (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

/-- Exact $\pm 1$-valued Rademacher sample sequence $\xi_{i,t}^r(\omega) \in \{-1, 1\}$. -/
def ceXi (r : ℕ) (_ : Fin 1) (t : ℕ) (ω : ceOmega) : ℝ := ceSgn (ω (r, t))

theorem ceXi_def (r : ℕ) (i : Fin 1) (t : ℕ) (ω : ceOmega) :
    ceXi r i t ω = if 0 ≤ ω (r, t) then 1 else -1 := by rw [ceXi, ceSgn]

/-- Full-coordinate mask $S_r \equiv \{0\}$ for $K = d = 1$. -/
def ceMask (_ : ℕ) (_ : ceOmega) : Finset (Fin 1) := Finset.univ

@[simp]
theorem ceMask_apply (r : ℕ) (ω : ceOmega) : ceMask r ω = Finset.univ := by rw [ceMask]

/-! ### Calculus, smoothness, and timing properties -/

theorem ce_isWorkerTiming : IsWorkerTiming ceTauWorker 1 0 := by
  rw [isWorkerTiming_iff]
  exact ⟨le_rfl, fun _ ↦ Nat.one_pos, le_rfl, dvd_zero _⟩

theorem ce_tauLcm_eq : tauLcm ceTauWorker = 1 := by
  rw [tauLcm_def]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    simp [Fin.eq_zero i]
  rw [huniv, Finset.lcm_singleton, ceTauWorker_apply]
  simp

theorem ce_preCommSteps_eq (i : Fin 1) : preCommSteps ceTauWorker 1 i = 1 := by
  rw [preCommSteps_def, ce_tauLcm_eq, ceTauWorker_apply]

theorem ce_overlapSteps_eq (i : Fin 1) : overlapSteps ceTauWorker 0 i = 0 := by
  rw [overlapSteps_def, ceTauWorker_apply]

theorem ce_totalLocalSteps_eq (i : Fin 1) : totalLocalSteps ceTauWorker 1 0 i = 1 := by
  rw [totalLocalSteps_apply, ce_preCommSteps_eq, ce_overlapSteps_eq]

theorem ce_avgSteps_eq : avgSteps (totalLocalSteps ceTauWorker 1 0) = 1 := by
  rw [avgSteps_def]
  simp_rw [ce_totalLocalSteps_eq]
  simp

theorem ce_maxSteps_eq : maxSteps (totalLocalSteps ceTauWorker 1 0) = 1 := by
  rw [maxSteps_def]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    simp [Fin.eq_zero i]
  rw [huniv, Finset.sup_singleton, ce_totalLocalSteps_eq]

theorem ce_psiDrift_eq : psiDrift (totalLocalSteps ceTauWorker 1 0) = 0 := by
  rw [psiDrift_def]
  simp_rw [ce_totalLocalSteps_eq]
  simp

theorem ce_sumSqSteps_preComm : sumSqSteps (preCommSteps ceTauWorker 1) = 1 := by
  rw [sumSqSteps_def]
  simp_rw [ce_preCommSteps_eq]
  simp

theorem ce_sumSqSteps_overlap : sumSqSteps (overlapSteps ceTauWorker 0) = 0 := by
  rw [sumSqSteps_def]
  simp_rw [ce_overlapSteps_eq]
  simp

theorem ce_complementFraction_eq : complementFraction 1 1 = 0 := by
  rw [complementFraction_def, sparsityFraction_def]
  norm_num

theorem ce_isLowerBoundedBy : IsLowerBoundedBy ceF ceFStar := by
  rw [isLowerBoundedBy_iff]
  intro x
  rw [ceFStar_def, ceF_def]
  have h1 : (1 : ℝ) ≤ 1 + (x 0) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + (x 0) ^ 2) := Real.sqrt_le_sqrt h1

theorem ceDelta_gt_two_fifths : (2 / 5 : ℝ) < ceDelta := by
  rw [ceDelta_def, ceF_def, ceX0_apply, ceFStar_def]
  have hsq : (7 / 5 : ℝ) ^ 2 < 1 + (1 : ℝ) ^ 2 := by norm_num
  have hsqrt : (7 / 5 : ℝ) < Real.sqrt (1 + (1 : ℝ) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr hsq
  linarith

theorem ceDelta_lt_half : ceDelta < 1 / 2 := by
  rw [ceDelta_def, ceF_def, ceX0_apply, ceFStar_def]
  have hsq : 1 + (1 : ℝ) ^ 2 < (3 / 2 : ℝ) ^ 2 := by norm_num
  have hsqrt : Real.sqrt (1 + (1 : ℝ) ^ 2) < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr hsq
  linarith

private lemma ceF_hasDerivAt_scalar (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (ceDeriv u) u := by
  have hpos : 1 + u ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_add 1
  have hsqrt := hinner.sqrt hpos
  convert hsqrt using 1
  rw [ceDeriv_def]
  have hsq_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hsq_pos.ne']

theorem ceF_hasGradientAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt ceF (WithLp.toLp 2 (fun _ ↦ ceDeriv (x 0))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfderiv :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (1 + (y 0) ^ 2))
        (ceDeriv (x 0) • L0) x :=
    (ceF_hasDerivAt_scalar (L0 x)).comp_hasFDerivAt x L0.hasFDerivAt
  have hceF : ceF = fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (1 + (y 0) ^ 2) :=
    funext ceF_def
  rw [hceF]
  convert hfderiv using 1
  ext y
  rw [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul, PiLp.inner_apply]
  simp [L0, mul_comm]

theorem ceF_gradient (x : EuclideanSpace ℝ (Fin 1)) :
    gradient ceF x = WithLp.toLp 2 (fun _ ↦ ceDeriv (x 0)) :=
  (ceF_hasGradientAt x).gradient

private lemma ceDeriv_hasDerivAt (u : ℝ) :
    HasDerivAt ceDeriv (((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))⁻¹) u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr hpos
  have hden : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) (ceDeriv u) u :=
    ceF_hasDerivAt_scalar u
  have hdiv := (hasDerivAt_id u).div hden hsq_pos.ne'
  have hcongr : ceDeriv = id / (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) := by
    ext t
    rw [ceDeriv_def]
    rfl
  rw [hcongr]
  convert hdiv using 1
  rw [ceDeriv_def]
  have hsq_sq : (Real.sqrt (1 + u ^ 2)) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hsq_pos.ne']
  rw [hsq_sq]
  simp only [id_eq]
  ring

theorem ceDeriv_abs_le_one (u : ℝ) : |ceDeriv u| ≤ 1 := by
  rw [ceDeriv_def, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  have hle : |u| ^ 2 ≤ 1 + u ^ 2 := by
    rw [sq_abs]
    linarith
  exact Real.le_sqrt_of_sq_le hle

theorem ceDeriv_lipschitz (u v : ℝ) : |ceDeriv u - ceDeriv v| ≤ |u - v| := by
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ ceDeriv t := fun t ↦
    (ceDeriv_hasDerivAt t).differentiableAt
  have hbound : ∀ t : ℝ, ‖deriv ceDeriv t‖ ≤ (1 : ℝ) := by
    intro t
    rw [(ceDeriv_hasDerivAt t).deriv, Real.norm_eq_abs]
    have hpos : (1 : ℝ) ≤ (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by
      have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have h2 : (1 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.mpr h1
      nlinarith
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hpos
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ hdiff t) (fun t _ ↦ hbound t) (Set.mem_univ v) (Set.mem_univ u)
  simpa only [Real.norm_eq_abs, one_mul] using hmv

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

theorem ce_isLSmooth : IsLSmooth ceF ceL := by
  rw [isLSmooth_iff, ceL_def]
  refine ⟨one_pos, fun x ↦ (ceF_hasGradientAt x).differentiableAt, fun x y ↦ ?_⟩
  rw [ceF_gradient, ceF_gradient, one_mul, norm_fin1_eq_abs, norm_fin1_eq_abs]
  simpa using ceDeriv_lipschitz (x 0) (y 0)

/-! ### Probability space and standing stochastic assumptions -/

theorem ceP_isProbabilityMeasure : IsProbabilityMeasure ceP := by
  rw [ceP_def]
  infer_instance

private lemma measurable_ceSgn : Measurable ceSgn := by
  have heq : ceSgn = fun a : ℝ ↦ if 0 ≤ a then (1 : ℝ) else -1 := by
    ext a
    rw [ceSgn]
  rw [heq]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem measurable_ceXi (r : ℕ) (i : Fin 1) (t : ℕ) : Measurable (ceXi r i t) := by
  have hcomp : ceXi r i t = ceSgn ∘ (fun ω : ceOmega ↦ ω (r, t)) := by
    ext ω
    rw [Function.comp_apply, ceXi_def, ceSgn]
  rw [hcomp]
  exact measurable_ceSgn.comp (measurable_pi_apply (r, t))

theorem ceXi_abs_eq_one (r : ℕ) (i : Fin 1) (t : ℕ) (ω : ceOmega) : |ceXi r i t ω| = 1 := by
  rw [ceXi_def]
  split_ifs <;> norm_num

theorem ceXi_sq_eq_one (r : ℕ) (i : Fin 1) (t : ℕ) (ω : ceOmega) : ceXi r i t ω ^ 2 = 1 := by
  rw [ceXi_def]
  split_ifs <;> norm_num

theorem ceP_map_ceXi (r : ℕ) (i : Fin 1) (t : ℕ) :
    ceP.map (ceXi r i t) = TauCeti.Probability.rademacherMeasure := by
  have hcomp : ceXi r i t = ceSgn ∘ (fun ω : ceOmega ↦ ω (r, t)) := by
    ext ω
    rw [Function.comp_apply, ceXi_def, ceSgn]
  rw [hcomp, ← Measure.map_map measurable_ceSgn (measurable_pi_apply (r, t))]
  have heval : ceP.map (fun ω : ceOmega ↦ ω (r, t)) = TauCeti.Probability.rademacherMeasure := by
    rw [ceP_def]
    exact Measure.infinitePi_map_eval
      (fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure) (r, t)
  rw [heval, TauCeti.Probability.rademacherMeasure_eq,
    Measure.map_add _ _ measurable_ceSgn,
    Measure.map_smul _ measurable_ceSgn.aemeasurable,
    Measure.map_smul _ measurable_ceSgn.aemeasurable,
    Measure.map_dirac' measurable_ceSgn (-1 : ℝ),
    Measure.map_dirac' measurable_ceSgn (1 : ℝ)]
  have hs1 : ceSgn (-1 : ℝ) = -1 := by rw [ceSgn]; norm_num
  have hs2 : ceSgn (1 : ℝ) = 1 := by rw [ceSgn]; norm_num
  rw [hs1, hs2]

private lemma iIndepFun_ceOmega_coords :
    iIndepFun (fun (k : ℕ × ℕ) (ω : ceOmega) ↦ ω k) ceP := by
  rw [ceP_def]
  simpa using (iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ TauCeti.Probability.rademacherMeasure)
    (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))

theorem ce_areSamplesAndMasksIndep : AreSamplesAndMasksIndep ceP ceXi ceMask := by
  rw [areSamplesAndMasksIndep_iff]
  refine ⟨measurable_ceXi, fun _ ↦ measurable_const, ?_⟩
  have : IsProbabilityMeasure ceP := ceP_isProbabilityMeasure
  let key : (ℕ × Fin 1 × ℕ) → (ℕ × ℕ) := fun p ↦ (p.1, p.2.2)
  have hkey_inj : Function.Injective key := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hab
    simp only [key, Prod.mk.injEq] at hab
    simp [hab.1, Subsingleton.elim a2 b2, hab.2]
  have hxi_indep :
      iIndep
        (fun p : ℕ × Fin 1 × ℕ ↦
          MeasurableSpace.comap (ceXi p.1 p.2.1 p.2.2) inferInstance)
        ceP := by
    have hcoords : iIndep
        (fun p : ℕ × Fin 1 × ℕ ↦
          MeasurableSpace.comap (fun ω : ceOmega ↦ ω (key p)) inferInstance) ceP :=
      (iIndepFun_ceOmega_coords.precomp hkey_inj).iIndep
    refine iIndep_of_iIndep_of_le hcoords fun p ↦ ?_
    have hcomp : ceXi p.1 p.2.1 p.2.2 = ceSgn ∘ (fun ω : ceOmega ↦ ω (key p)) := by
      ext ω
      rw [Function.comp_apply, ceXi_def, ceSgn]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_ceSgn.comap_le
  rw [iIndep_iff]
  intro s f hf
  classical
  have hmask_triv : ∀ r : ℕ, Sum.inr r ∈ s → f (Sum.inr r) = ∅ ∨ f (Sum.inr r) = Set.univ := by
    intro r hr
    have hm := hf (Sum.inr r) hr
    change MeasurableSet[MeasurableSpace.comap (ceMask r) inferInstance] (f (Sum.inr r)) at hm
    rcases hm with ⟨t, _, ht⟩
    by_cases hmem : (Finset.univ : Finset (Fin 1)) ∈ t
    · exact Or.inr (by
        rw [← ht]
        ext ω
        simp only [Set.mem_preimage, ceMask_apply, Set.mem_univ, iff_true]
        exact hmem)
    · exact Or.inl (by
        rw [← ht]
        ext ω
        simp only [Set.mem_preimage, ceMask_apply, Set.mem_empty_iff_false, iff_false]
        exact hmem)
  by_cases hempty : ∃ r : ℕ, Sum.inr r ∈ s ∧ f (Sum.inr r) = ∅
  · rcases hempty with ⟨r, hr_mem, hr_empty⟩
    have hinter : (⋂ i ∈ s, f i) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨Sum.inr r, hr_mem, by rw [hr_empty]; exact id⟩
    rw [hinter, measure_empty, Finset.prod_eq_zero hr_mem (by rw [hr_empty, measure_empty])]
  · have huniv : ∀ r : ℕ, Sum.inr r ∈ s → f (Sum.inr r) = Set.univ := fun r hr ↦
      (hmask_triv r hr).elim (fun h0 ↦ False.elim (hempty ⟨r, hr, h0⟩)) id
    let sL : Finset (ℕ × Fin 1 × ℕ) := s.preimage Sum.inl Sum.inl_injective.injOn
    have hinter : (⋂ i ∈ s, f i) = ⋂ p ∈ sL, f (Sum.inl p) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_preimage, sL]
      refine ⟨fun h p hp ↦ h (Sum.inl p) hp, fun h i hi ↦ ?_⟩
      cases i with
      | inl p => exact h p hi
      | inr r => rw [huniv r hi]; trivial
    have hsplit : (∏ i ∈ s, ceP (f i)) = ∏ i ∈ s.filter (fun i ↦ i.isLeft = true), ceP (f i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not s (fun i ↦ i.isLeft = true)]
      have hones : (∏ i ∈ s.filter (fun i ↦ ¬ i.isLeft = true), ceP (f i)) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        cases i with
        | inl _ => simp at hi
        | inr r => rw [huniv r hi.1, measure_univ]
      rw [hones, mul_one]
    have hprod : (∏ i ∈ s, ceP (f i)) = ∏ p ∈ sL, ceP (f (Sum.inl p)) := by
      rw [hsplit]
      refine (Finset.prod_bij (fun p _ ↦ Sum.inl p)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hp, rfl⟩)
        (fun _ _ _ _ h ↦ Sum.inl_injective h) ?_ (fun _ _ ↦ rfl)).symm
      intro i hi
      rw [Finset.mem_filter] at hi
      cases i with
      | inl p => exact ⟨p, Finset.mem_preimage.mpr hi.1, rfl⟩
      | inr _ => simp at hi
    rw [hinter, hprod]
    refine hxi_indep.meas_biInter fun p hp ↦ ?_
    exact hf (Sum.inl p) (Finset.mem_preimage.mp hp)

theorem ce_isRandKMaskSeq : IsRandKMaskSeq ceP (le_refl 1) ceMask := by
  rw [isRandKMaskSeq_iff]
  refine ⟨fun _ ↦ measurable_const, fun r ↦ ?_⟩
  have : IsProbabilityMeasure ceP := ceP_isProbabilityMeasure
  have hmap : ceP.map (ceMask r) = Measure.dirac (Finset.univ : Finset (Fin 1)) := by
    have hfun : ceMask r = fun _ : ceOmega ↦ (Finset.univ : Finset (Fin 1)) :=
      funext (ceMask_apply r)
    rw [hfun, Measure.map_const, measure_univ, one_smul]
  have hrand : Optimization.randKMeasure (Fin 1) (k := 1) (by simp) =
      Measure.dirac (Finset.univ : Finset (Fin 1)) := by
    rw [Optimization.randKMeasure_def]
    have hpmf :
        Optimization.randKPMF (Fin 1) (k := 1) (by simp) =
          PMF.pure (Finset.univ : Finset (Fin 1)) := by
      ext S
      rw [Optimization.randKPMF_def, PMF.pure_apply]
      have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
      have hmem : S ∈ (Finset.univ : Finset (Fin 1)).powersetCard 1 ↔ S = Finset.univ := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun ⟨_, hsc⟩ ↦ Finset.eq_univ_of_card S (by simpa [hcard] using hsc),
          fun hS ↦ by subst hS; simp⟩
      have hpc : ((Finset.univ : Finset (Fin 1)).powersetCard 1).card = 1 := by
        rw [Finset.card_powersetCard, Finset.card_univ, hcard, Nat.choose_self]
      split_ifs <;> simp_all
    rw [hpmf, PMF.toMeasure_pure]
  rw [hmap, hrand]

private lemma ceDeriv_continuous : Continuous ceDeriv := by
  rw [show ceDeriv = fun u : ℝ ↦ u / Real.sqrt (1 + u ^ 2) from funext ceDeriv_def]
  exact continuous_id.div (Real.continuous_sqrt.comp (by fun_prop))
    fun u ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma ceG_measurable (i : Fin 1) : Measurable (Function.uncurry (ceG i)) := by
  have hcont_grad : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ gradient ceF x) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ gradient ceF x) =
        fun x ↦ WithLp.toLp 2 (fun _ ↦ ceDeriv (x 0)) from funext ceF_gradient]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦
      ceDeriv_continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))
  have hcont : Continuous (Function.uncurry (ceG i)) := by
    change Continuous (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ceG i p.1 p.2)
    simp_rw [ceG_def]
    refine (hcont_grad.comp continuous_fst).add ?_
    refine Continuous.const_smul ?_ (1 / 2 : ℝ)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_id)).comp continuous_snd
  exact hcont.measurable

theorem ce_isUnbiasedGrad : IsUnbiasedGrad ceP ceF ceG ceXi := by
  rw [isUnbiasedGrad_iff]
  refine ⟨ceG_measurable, fun r i t x ↦ ?_, fun r i t x ↦ ?_⟩
  · rw [ceP_map_ceXi]
    exact TauCeti.Probability.integrable_rademacherMeasure _
  · rw [ceP_map_ceXi, TauCeti.Probability.integral_rademacherMeasure]
    simp only [ceG_def]
    ext j
    simp
    ring

theorem ce_hasBoundedVariance : HasBoundedVariance ceP ceF ceG ceXi ceSigma := by
  rw [hasBoundedVariance_iff]
  refine ⟨ceG_measurable, fun r i t x ↦ ?_, fun r i t x ↦ ?_⟩
  · rw [ceP_map_ceXi]
    exact TauCeti.Probability.integrable_rademacherMeasure _
  · rw [ceP_map_ceXi, TauCeti.Probability.integral_rademacherMeasure, ceSigma_def]
    have hnorm : ∀ z : ℝ, ‖ceG i x z - gradient ceF x‖ ^ 2 = (1 / 4 : ℝ) * z ^ 2 := by
      intro z
      rw [ceG_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        norm_fin1_eq_abs]
      simp only [mul_pow, sq_abs]
      ring
    simp_rw [hnorm]
    norm_num

theorem ce_hasBoundedSecondMoment : HasBoundedSecondMoment ceP ceG ceXi ceGConst := by
  rw [hasBoundedSecondMoment_iff, ceGConst_def]
  refine ⟨by norm_num, ceG_measurable, fun r i t x ↦ ?_, fun r i t x ↦ ?_⟩
  · rw [ceP_map_ceXi]
    exact TauCeti.Probability.integrable_rademacherMeasure _
  · rw [ceP_map_ceXi, TauCeti.Probability.integral_rademacherMeasure]
    have hgrad_le : ‖gradient ceF x‖ ≤ 1 := by
      rw [ceF_gradient, norm_fin1_eq_abs, PiLp.toLp_apply]
      exact ceDeriv_abs_le_one (x 0)
    have hpm : ∀ z : ℝ, |z| = 1 → ‖ceG i x z‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      intro z hz
      have h2 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ z)‖ = 1 := by
        rw [norm_fin1_eq_abs, PiLp.toLp_apply]
        exact hz
      have htri : ‖ceG i x z‖ ≤ 3 / 2 := by
        rw [ceG_def]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), h2]
        linarith
      nlinarith [norm_nonneg (ceG i x z)]
    have hm1 := hpm (-1) (by norm_num)
    have hp1 := hpm 1 (by norm_num)
    simp only [smul_eq_mul]
    linarith

theorem ce_joint_nonvacuity :
    IsWorkerTiming ceTauWorker 1 0 ∧
    (1 : ℕ) ≤ 1 ∧
    (0 : ℝ) < 1 ∧
    complementFraction 1 1 * (1 + 1) * (1 + 1) < 1 ∧
    IsLowerBoundedBy ceF ceFStar ∧
    IsLSmooth ceF ceL ∧
    AreSamplesAndMasksIndep ceP ceXi ceMask ∧
    IsRandKMaskSeq ceP (le_refl 1) ceMask ∧
    IsUnbiasedGrad ceP ceF ceG ceXi ∧
    0 < ceSigma ∧ HasBoundedVariance ceP ceF ceG ceXi ceSigma ∧
    HasBoundedSecondMoment ceP ceG ceXi ceGConst ∧
    (2 / 5 : ℝ) < ceDelta :=
  ⟨ce_isWorkerTiming, le_rfl, one_pos, by rw [ce_complementFraction_eq]; norm_num,
    ce_isLowerBoundedBy, ce_isLSmooth, ce_areSamplesAndMasksIndep, ce_isRandKMaskSeq,
    ce_isUnbiasedGrad, by rw [ceSigma_def]; norm_num, ce_hasBoundedVariance,
    ce_hasBoundedSecondMoment, ceDelta_gt_two_fifths⟩

/-! ### 1D trajectory reduction and pointwise bounds -/

/-- Scalar 0-coordinate trajectory $u_r(\omega) = (x_0^r(\omega))_0$ of the counterexample. -/
def ceScalar (η : ℝ) (r : ℕ) (ω : ceOmega) : ℝ :=
  xRound ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω 0 0

theorem ceScalar_def (η : ℝ) (r : ℕ) (ω : ceOmega) :
    ceScalar η r ω = xRound ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω 0 0 := by
  rw [ceScalar]

@[simp]
theorem ceScalar_zero (η : ℝ) (ω : ceOmega) : ceScalar η 0 ω = 1 := by
  rw [ceScalar_def, xRound_zero, ceXInit_apply, ceX0_apply]

theorem ceScalar_succ (η : ℝ) (r : ℕ) (ω : ceOmega) :
    ceScalar η (r + 1) ω =
      ceScalar η r ω - η * (ceDeriv (ceScalar η r ω) + (1 / 2 : ℝ) * ceXi r 0 0 ω) := by
  rw [ceScalar_def, xRound_succ, ceScalar_def]
  have hy : yRound ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω 0 =
      xRound ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω 0 -
        η • ceG 0 (xRound ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω 0)
          (ceXi r 0 0 ω) := by
    rw [yRound_apply, ce_preCommSteps_eq, wLocal_succ, wLocal_zero]
  have hz : zRound ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω 0 =
      yRound ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω 0 := by
    rw [zRound_apply, yRound_apply, ce_totalLocalSteps_eq, ce_preCommSteps_eq]
  have hm : serverMessage (ceMask r ω)
      (yRound ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω) =
      yRound ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω 0 := by
    rw [serverMessage_eq_maskProj_workerAvg, ceMask_apply]
    ext j
    simp [workerAvg_def, Fin.eq_zero j]
  rw [hz, hm, ceMask_apply]
  simp only [delayCorrectedMerge_apply, Finset.mem_univ, ↓reduceIte, sub_self, add_zero]
  rw [hy, ceG_def, ceF_gradient]
  simp [smul_eq_mul]
  ring

theorem ce_xAvg_apply (η : ℝ) (r : ℕ) (ω : ceOmega) (j : Fin 1) :
    xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω j = ceScalar η r ω := by
  rw [xAvg_def, workerAvg_def, ceScalar_def]
  simp [Fin.eq_zero j]

theorem ce_f_xAvg_eq (η : ℝ) (r : ℕ) (ω : ceOmega) :
    ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω) =
      Real.sqrt (1 + (ceScalar η r ω) ^ 2) := by
  rw [ceF_def, ce_xAvg_apply]

theorem ce_grad_norm_sq_eq (η : ℝ) (r : ℕ) (ω : ceOmega) :
    ‖gradient ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2 =
      (ceDeriv (ceScalar η r ω)) ^ 2 := by
  rw [ceF_gradient, ce_xAvg_apply, norm_fin1_eq_abs]
  simp [sq_abs]

private lemma one_step_invariant {u z η : ℝ} (hu : |u| ≤ 5 / 4) (hz : z = 1 ∨ z = -1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    |u - η * (ceDeriv u + (1 / 2 : ℝ) * z)| ≤ 5 / 4 := by
  have hz_abs : |z| = 1 := by rcases hz with rfl | rfl <;> norm_num
  have hbound : |ceDeriv u + (1 / 2 : ℝ) * z| ≤ 3 / 2 := by
    have h1 : |ceDeriv u| ≤ 1 := ceDeriv_abs_le_one u
    have h2 : |(1 / 2 : ℝ) * z| = 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num), hz_abs, mul_one]
    exact (abs_add_le _ _).trans (by linarith)
  by_cases hu1 : |u| ≤ 1
  · have htri := abs_sub u (η * (ceDeriv u + (1 / 2 : ℝ) * z))
    rw [abs_mul, abs_of_pos hη0] at htri
    nlinarith
  · rw [not_le] at hu1
    rcases le_or_gt 0 u with hu0 | hu0
    · have hu_gt1 : 1 < u := by rwa [abs_of_nonneg hu0] at hu1
      have hu_le : u ≤ 5 / 4 := by rwa [abs_of_nonneg hu0] at hu
      have hderiv_gt : (1 / 2 : ℝ) < ceDeriv u := by
        rw [ceDeriv_def, lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have hsq : 1 + u ^ 2 < (2 * u) ^ 2 := by nlinarith
        have hsqrt : Real.sqrt (1 + u ^ 2) < 2 * u := (Real.sqrt_lt' (by linarith)).mpr hsq
        linarith
      have hstep_pos : 0 < ceDeriv u + (1 / 2 : ℝ) * z := by
        rcases hz with rfl | rfl <;> linarith
      have hstep_le : ceDeriv u + (1 / 2 : ℝ) * z ≤ 3 / 2 := (le_abs_self _).trans hbound
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · have hu_lt : u < -1 := by
        have h := hu1
        rw [abs_of_neg hu0] at h
        linarith
      have hu_ge : -(5 / 4 : ℝ) ≤ u := by
        have h := hu
        rw [abs_of_neg hu0] at h
        linarith
      have hderiv_lt : ceDeriv u < -(1 / 2 : ℝ) := by
        rw [ceDeriv_def, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have hsq : 1 + u ^ 2 < (-2 * u) ^ 2 := by nlinarith
        have hsqrt := (Real.sqrt_lt' (by linarith)).mpr hsq
        linarith
      have hstep_neg : ceDeriv u + (1 / 2 : ℝ) * z < 0 := by
        rcases hz with rfl | rfl <;> linarith
      have hstep_ge : -(3 / 2 : ℝ) ≤ ceDeriv u + (1 / 2 : ℝ) * z := by
        have := (abs_le.mp hbound).1
        linarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem ceScalar_abs_le_five_fourths {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (r : ℕ) (ω : ceOmega) : |ceScalar η r ω| ≤ 5 / 4 := by
  induction r with
  | zero => rw [ceScalar_zero]; norm_num
  | succ r ih =>
    rw [ceScalar_succ]
    refine one_step_invariant ih ?_ hη0 hη8
    rw [ceXi_def]
    split_ifs <;> simp

theorem ceScalar_sub_one_abs_le {η : ℝ} (hη0 : 0 < η) (r : ℕ) (ω : ceOmega) :
    |ceScalar η r ω - 1| ≤ (3 / 2 : ℝ) * η * (r : ℝ) := by
  induction r with
  | zero => rw [ceScalar_zero]; norm_num
  | succ r ih =>
    rw [ceScalar_succ, Nat.cast_succ]
    have hstep : |ceScalar η r ω - η * (ceDeriv (ceScalar η r ω) + (1 / 2 : ℝ) * ceXi r 0 0 ω) -
        ceScalar η r ω| ≤ (3 / 2 : ℝ) * η := by
      have hdiff : ceScalar η r ω - η * (ceDeriv (ceScalar η r ω) +
          (1 / 2 : ℝ) * ceXi r 0 0 ω) - ceScalar η r ω =
          -(η * (ceDeriv (ceScalar η r ω) + (1 / 2 : ℝ) * ceXi r 0 0 ω)) := by ring
      rw [hdiff, abs_neg, abs_mul, abs_of_pos hη0]
      have h1 : |ceDeriv (ceScalar η r ω)| ≤ 1 := ceDeriv_abs_le_one _
      have h2 : |(1 / 2 : ℝ) * ceXi r 0 0 ω| = 1 / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num), ceXi_abs_eq_one, mul_one]
      have hsum : |ceDeriv (ceScalar η r ω) + (1 / 2 : ℝ) * ceXi r 0 0 ω| ≤ 3 / 2 :=
        (abs_add_le _ _).trans (by linarith)
      nlinarith
    have htri := abs_add_le
      (ceScalar η r ω - η * (ceDeriv (ceScalar η r ω) + (1 / 2 : ℝ) * ceXi r 0 0 ω) -
        ceScalar η r ω)
      (ceScalar η r ω - 1)
    have hid : ceScalar η r ω - η * (ceDeriv (ceScalar η r ω) + (1 / 2 : ℝ) * ceXi r 0 0 ω) -
        ceScalar η r ω + (ceScalar η r ω - 1) =
        ceScalar η r ω - η * (ceDeriv (ceScalar η r ω) + (1 / 2 : ℝ) * ceXi r 0 0 ω) - 1 := by
      ring
    rw [hid] at htri
    linarith

/-! ### Measurability, independence, and pseudo-Huber quadratic lower bound -/

private def cePrefixSeq (η : ℝ) : (r : ℕ) → (Fin r → ℝ) → ℝ
  | 0, _ => 1
  | r + 1, v =>
      let prev := cePrefixSeq η r (fun k : Fin r ↦ v ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
      prev - η * (ceDeriv prev + (1 / 2 : ℝ) * ceSgn (v ⟨r, Nat.lt_succ_self r⟩))

private lemma measurable_cePrefixSeq (η : ℝ) (r : ℕ) : Measurable (cePrefixSeq η r) := by
  induction r with
  | zero =>
    change Measurable (fun _ : Fin 0 → ℝ ↦ (1 : ℝ))
    exact measurable_const
  | succ r ih =>
    have hrest : Measurable (fun v : Fin (r + 1) → ℝ ↦
        cePrefixSeq η r (fun k : Fin r ↦ v ⟨k.1, Nat.lt_succ_of_lt k.2⟩)) :=
      ih.comp (measurable_pi_iff.mpr fun k ↦
        measurable_pi_apply (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (r + 1)))
    have hlast : Measurable (fun v : Fin (r + 1) → ℝ ↦ ceSgn (v ⟨r, Nat.lt_succ_self r⟩)) :=
      measurable_ceSgn.comp (measurable_pi_apply (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)))
    exact hrest.sub (measurable_const.mul ((ceDeriv_continuous.measurable.comp hrest).add
      (measurable_const.mul hlast)))

private lemma ceScalar_eq_cePrefixSeq (η : ℝ) (r : ℕ) (ω : ceOmega) :
    ceScalar η r ω = cePrefixSeq η r (fun k : Fin r ↦ ω (k.1, 0)) := by
  induction r with
  | zero => rw [ceScalar_zero]; rfl
  | succ r ih => rw [ceScalar_succ, ih]; rfl

theorem measurable_ceScalar (η : ℝ) (r : ℕ) : Measurable (ceScalar η r) := by
  rw [show ceScalar η r = fun ω ↦ cePrefixSeq η r (fun k : Fin r ↦ ω (k.1, 0)) from
    funext (ceScalar_eq_cePrefixSeq η r)]
  exact (measurable_cePrefixSeq η r).comp
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k.1, 0))

private lemma indepFun_ceDeriv_ceScalar_ceXi (η : ℝ) (r : ℕ) :
    (fun ω ↦ ceDeriv (ceScalar η r ω)) ⟂ᵢ[ceP] (ceXi r 0 0) := by
  let S : Finset (ℕ × ℕ) := (Finset.range r).image (fun k ↦ (k, 0))
  let T : Finset (ℕ × ℕ) := {(r, 0)}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp [S]
  have hind := iIndepFun_ceOmega_coords.indepFun_finset S T hST (fun _ ↦ measurable_pi_apply _)
  let f1 : (S → ℝ) → ℝ := fun g ↦
    ceDeriv (cePrefixSeq η r (fun k : Fin r ↦
      g ⟨(k.1, 0), Finset.mem_image.mpr ⟨k.1, Finset.mem_range.mpr k.2, rfl⟩⟩))
  let f2 : (T → ℝ) → ℝ := fun g ↦ ceSgn (g ⟨(r, 0), Finset.mem_singleton_self (r, 0)⟩)
  have hf1_meas : Measurable f1 :=
    ceDeriv_continuous.measurable.comp ((measurable_cePrefixSeq η r).comp
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _))
  have hf2_meas : Measurable f2 := measurable_ceSgn.comp (measurable_pi_apply _)
  have hcomp := hind.comp hf1_meas hf2_meas
  convert hcomp using 1
  · ext ω
    simp [f1, ceScalar_eq_cePrefixSeq]
  · ext ω
    rw [Function.comp_apply, ceXi_def]
    rfl

theorem pseudoHuber_quadratic_lower {x y : ℝ} (hx : |x| ≤ 5 / 4) (hy : |y| ≤ 5 / 4) :
    (y - x) ^ 2 / 14 ≤
      Real.sqrt (1 + y ^ 2) - Real.sqrt (1 + x ^ 2) - ceDeriv x * (y - x) := by
  set sx := Real.sqrt (1 + x ^ 2)
  set sy := Real.sqrt (1 + y ^ 2)
  have hsx_pos : 0 < sx := Real.sqrt_pos.mpr (by positivity)
  have hsy_pos : 0 < sy := Real.sqrt_pos.mpr (by positivity)
  have hsx_sq : sx ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hsy_sq : sy ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff_sq : (sx * sy) ^ 2 - (1 + x * y) ^ 2 = (y - x) ^ 2 := by
    calc
      (sx * sy) ^ 2 - (1 + x * y) ^ 2 = sx ^ 2 * sy ^ 2 - (1 + x * y) ^ 2 := by ring
      _ = (1 + x ^ 2) * (1 + y ^ 2) - (1 + x * y) ^ 2 := by rw [hsx_sq, hsy_sq]
      _ = (y - x) ^ 2 := by ring
  have hsq_le : (1 + x * y) ^ 2 ≤ (sx * sy) ^ 2 := by nlinarith [sq_nonneg (y - x)]
  have hle_abs : |1 + x * y| ≤ sx * sy := by
    have habs : |1 + x * y| ≤ |sx * sy| := sq_le_sq.mp hsq_le
    rwa [abs_of_pos (mul_pos hsx_pos hsy_pos)] at habs
  have hprod_nonneg : 0 ≤ sx * sy - (1 + x * y) := by linarith [(abs_le.mp hle_abs).2]
  have hsum_nonneg : 0 ≤ sx * sy + (1 + x * y) := by linarith [(abs_le.mp hle_abs).1]
  have hsx_lt : sx < 13 / 8 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have hx2 : x ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp hx]
    linarith
  have hsy_lt : sy < 13 / 8 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have hy2 : y ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp hy]
    linarith
  have hxy_le : 1 + x * y ≤ 41 / 16 := by
    have h1 : |x * y| ≤ 25 / 16 := by
      rw [abs_mul]
      nlinarith [abs_nonneg x, abs_nonneg y]
    linarith [(abs_le.mp h1).2]
  have hden_le : sx * (sx * sy + (1 + x * y)) ≤ 14 := by
    have hss : sx * sy ≤ (13 / 8 : ℝ) * (13 / 8) := by
      nlinarith [hsx_pos, hsy_pos, hsx_lt, hsy_lt]
    have hinner : sx * sy + (1 + x * y) ≤ 333 / 64 := by linarith
    nlinarith [hsx_pos, hsx_lt, hinner, hsum_nonneg]
  have hmul : sx * (y - x) ^ 2 ≤ 14 * (sx * sy - (1 + x * y)) := by
    calc
      sx * (y - x) ^ 2 = sx * ((sx * sy) ^ 2 - (1 + x * y) ^ 2) := by rw [hdiff_sq]
      _ = sx * (sx * sy + (1 + x * y)) * (sx * sy - (1 + x * y)) := by ring
      _ ≤ 14 * (sx * sy - (1 + x * y)) := mul_le_mul_of_nonneg_right hden_le hprod_nonneg
  have hident : sx * (sy - sx - ceDeriv x * (y - x)) = sx * sy - (1 + x * y) := by
    rw [ceDeriv_def]
    calc
      sx * (sy - sx - x / sx * (y - x)) = sx * sy - sx ^ 2 - x * (y - x) := by
        field_simp [hsx_pos.ne']
      _ = sx * sy - (1 + x * y) := by rw [hsx_sq]; ring
  rw [← hident] at hmul
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 14)]
  have hmul' : sx * ((y - x) ^ 2) ≤ sx * ((sy - sx - ceDeriv x * (y - x)) * 14) := by linarith
  exact le_of_mul_le_mul_left hmul' hsx_pos

private lemma integrable_ceF_xAvg {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (r : ℕ) :
    Integrable (fun ω ↦ ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω))
      ceP := by
  have : IsProbabilityMeasure ceP := ceP_isProbabilityMeasure
  rw [show (fun ω ↦ ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)) =
      fun ω ↦ Real.sqrt (1 + (ceScalar η r ω) ^ 2) from funext (ce_f_xAvg_eq η r)]
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 2
    (Filter.Eventually.of_forall ?_)
  · exact Real.continuous_sqrt.measurable.comp
      (measurable_const.add ((measurable_ceScalar η r).pow_const 2))
  · intro ω
    have hbd := ceScalar_abs_le_five_fourths hη0 hη8 r ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hsq : (ceScalar η r ω) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp hbd]
    linarith

private lemma integrable_ce_grad_norm_sq (η : ℝ) (r : ℕ) :
    Integrable
      (fun ω ↦ ‖gradient ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2)
      ceP := by
  have : IsProbabilityMeasure ceP := ceP_isProbabilityMeasure
  rw [show (fun ω ↦ ‖gradient ceF
      (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2) =
      fun ω ↦ (ceDeriv (ceScalar η r ω)) ^ 2 from funext (ce_grad_norm_sq_eq η r)]
  refine Integrable.of_bound (Measurable.aestronglyMeasurable
      ((ceDeriv_continuous.measurable.comp (measurable_ceScalar η r)).pow_const 2))
    1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := ceDeriv_abs_le_one (ceScalar η r ω)
  nlinarith [abs_le.mp h1]

theorem ce_one_step_expected_lower {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (r : ℕ) :
    -η * ∫ ω,
        ‖gradient ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2 ∂ceP +
        η ^ 2 / 56 ≤
      ∫ ω, ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit (r + 1) ω) ∂ceP -
        ∫ ω, ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω) ∂ceP := by
  have : IsProbabilityMeasure ceP := ceP_isProbabilityMeasure
  let dVec := fun ω : ceOmega ↦ ceDeriv (ceScalar η r ω)
  let zVec := fun ω : ceOmega ↦ ceXi r 0 0 ω
  have hd_meas : Measurable dVec := ceDeriv_continuous.measurable.comp (measurable_ceScalar η r)
  have hz_meas : Measurable zVec := measurable_ceXi r 0 0
  have hint_prod : Integrable (fun ω ↦ dVec ω * zVec ω) ceP := by
    refine Integrable.of_bound ((hd_meas.mul hz_meas).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ceXi_abs_eq_one, mul_one]
    exact ceDeriv_abs_le_one _
  have hzero_xi : ∫ ω, zVec ω ∂ceP = 0 := by
    have hmap := integral_map hz_meas.aemeasurable
      (aestronglyMeasurable_id (μ := ceP.map zVec))
    rw [ceP_map_ceXi] at hmap
    simpa [zVec] using hmap.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hzero_cross : ∫ ω, dVec ω * zVec ω ∂ceP = 0 := by
    have hind := (indepFun_ceDeriv_ceScalar_ceXi η r).integral_mul_eq_mul_integral
      hd_meas.aestronglyMeasurable hz_meas.aestronglyMeasurable
    change ∫ ω, dVec ω * zVec ω ∂ceP = (∫ ω, dVec ω ∂ceP) * (∫ ω, zVec ω ∂ceP) at hind
    rw [hind, hzero_xi, mul_zero]
  let g1 : ceOmega → ℝ := fun ω ↦
    -η * ‖gradient ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2
  let g2 : ceOmega → ℝ := fun ω ↦ (η ^ 2 / 14 - η / 2) * (dVec ω * zVec ω)
  let g3 : ceOmega → ℝ := fun _ ↦ η ^ 2 / 56
  have hg1 : Integrable g1 ceP := (integrable_ce_grad_norm_sq η r).const_mul (-η)
  have hg2 : Integrable g2 ceP := hint_prod.const_mul (η ^ 2 / 14 - η / 2)
  have hg3 : Integrable g3 ceP := integrable_const _
  have hpt : ∀ ω : ceOmega, g1 ω + g2 ω + g3 ω ≤
      ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit (r + 1) ω) -
        ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω) := by
    intro ω
    dsimp [g1, g2, g3]
    rw [ce_f_xAvg_eq, ce_f_xAvg_eq, ce_grad_norm_sq_eq]
    have hquad := pseudoHuber_quadratic_lower
      (ceScalar_abs_le_five_fourths hη0 hη8 r ω)
      (ceScalar_abs_le_five_fourths hη0 hη8 (r + 1) ω)
    have hsucc : ceScalar η (r + 1) ω - ceScalar η r ω =
        -η * (dVec ω + (1 / 2 : ℝ) * zVec ω) := by
      rw [ceScalar_succ]
      dsimp [dVec, zVec]
      ring
    have hzsq : zVec ω ^ 2 = 1 := ceXi_sq_eq_one r 0 0 ω
    have hsq_lower : η ^ 2 / 56 + (η ^ 2 / 14) * (dVec ω * zVec ω) ≤
        (ceScalar η (r + 1) ω - ceScalar η r ω) ^ 2 / 14 := by
      rw [hsucc]
      have hid : (-η * (dVec ω + (1 / 2 : ℝ) * zVec ω)) ^ 2 / 14 =
          (η ^ 2 / 14) * dVec ω ^ 2 + (η ^ 2 / 14) * (dVec ω * zVec ω) +
            (η ^ 2 / 56) * zVec ω ^ 2 := by ring
      rw [hid, hzsq, mul_one]
      have hnn : 0 ≤ (η ^ 2 / 14) * dVec ω ^ 2 := by positivity
      linarith
    have hlin : ceDeriv (ceScalar η r ω) * (ceScalar η (r + 1) ω - ceScalar η r ω) =
        -η * dVec ω ^ 2 - (η / 2) * (dVec ω * zVec ω) := by
      rw [hsucc]
      dsimp [dVec]
      ring
    linarith
  have hint_rhs : Integrable
      (fun ω ↦ ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit (r + 1) ω) -
        ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)) ceP :=
    (integrable_ceF_xAvg hη0 hη8 (r + 1)).sub (integrable_ceF_xAvg hη0 hη8 r)
  have hint_mono := integral_mono ((hg1.add hg2).add hg3) hint_rhs hpt
  have hlhs_eq : ∫ ω, (g1 + g2 + g3) ω ∂ceP =
      -η * ∫ ω,
          ‖gradient ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2 ∂ceP +
        η ^ 2 / 56 := by
    change ∫ ω, (g1 ω + g2 ω + g3 ω) ∂ceP = _
    rw [integral_add (f := fun ω ↦ g1 ω + g2 ω) (g := g3) (hg1.add hg2) hg3,
      integral_add (f := g1) (g := g2) hg1 hg2]
    have hg1_int : ∫ ω, g1 ω ∂ceP =
        -η * ∫ ω,
            ‖gradient ceF
              (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2 ∂ceP :=
      integral_const_mul (-η) _
    have hg2_int : ∫ ω, g2 ω ∂ceP = 0 := by
      rw [show (∫ ω, g2 ω ∂ceP) = (η ^ 2 / 14 - η / 2) * ∫ ω, dVec ω * zVec ω ∂ceP from
          integral_const_mul _ _,
        hzero_cross, mul_zero]
    have hg3_int : ∫ ω, g3 ω ∂ceP = η ^ 2 / 56 := by
      rw [show g3 = fun _ ↦ η ^ 2 / 56 from rfl, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    rw [hg1_int, hg2_int, hg3_int, add_zero]
  rw [hlhs_eq, integral_sub (integrable_ceF_xAvg hη0 hη8 (r + 1)) (integrable_ceF_xAvg hη0 hη8 r)]
    at hint_mono
  exact hint_mono

theorem ce_expected_avg_grad_sq_lower {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    {R : ℕ} (hR : 1 ≤ R) :
    η / 56 - 1 / ((R : ℝ) * η) ≤
      ((R : ℝ))⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω,
          ‖gradient ceF
            (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2 ∂ceP := by
  have : IsProbabilityMeasure ceP := ceP_isProbabilityMeasure
  let F : ℕ → ℝ := fun r ↦
    ∫ ω, ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω) ∂ceP
  let G : ℕ → ℝ := fun r ↦
    ∫ ω, ‖gradient ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2 ∂ceP
  have hsum : ∑ r ∈ Finset.range R, (-η * G r + η ^ 2 / 56) ≤
      ∑ r ∈ Finset.range R, (F (r + 1) - F r) :=
    Finset.sum_le_sum fun r _ ↦ ce_one_step_expected_lower hη0 hη8 r
  rw [Finset.sum_range_sub F R, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hFR_le : F R ≤ 2 := by
    refine (integral_mono (integrable_ceF_xAvg hη0 hη8 R) (integrable_const 2) fun ω ↦ ?_).trans
      (by simp)
    rw [ce_f_xAvg_eq]
    have hbd := ceScalar_abs_le_five_fourths hη0 hη8 R ω
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hsq : (ceScalar η R ω) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith [abs_le.mp hbd]
    linarith
  have hF0_ge : 1 ≤ F 0 := by
    refine le_trans (by simp) (integral_mono (integrable_const 1) (integrable_ceF_xAvg hη0 hη8 0)
      fun ω ↦ ?_)
    rw [ce_f_xAvg_eq, ceScalar_zero]
    have h1 : (1 : ℝ) ≤ 1 + (1 : ℝ) ^ 2 := by norm_num
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (1 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hRη_pos : (0 : ℝ) < (R : ℝ) * η := mul_pos hR_pos hη0
  have hmul : (R : ℝ) * (η ^ 2 / 56) - 1 ≤ η * ∑ r ∈ Finset.range R, G r := by linarith
  have hdiv : ((R : ℝ) * (η ^ 2 / 56) - 1) / ((R : ℝ) * η) ≤
      (η * ∑ r ∈ Finset.range R, G r) / ((R : ℝ) * η) :=
    div_le_div_of_nonneg_right hmul hRη_pos.le
  have hleft : ((R : ℝ) * (η ^ 2 / 56) - 1) / ((R : ℝ) * η) = η / 56 - 1 / ((R : ℝ) * η) := by
    field_simp [hR_pos.ne', hη0.ne']
  have hright : (η * ∑ r ∈ Finset.range R, G r) / ((R : ℝ) * η) =
      ((R : ℝ))⁻¹ * ∑ r ∈ Finset.range R, G r := by
    field_simp [hR_pos.ne', hη0.ne']
  rw [hleft, hright] at hdiv
  exact hdiv

theorem ce_prefix_avg_grad_sq_lower {η : ℝ} (hη0 : 0 < η) {R : ℕ} (hR : 1 ≤ R) :
    ((R : ℝ) - 1 ≤ 1 / (4 * η) →
      1 / 4 ≤ ((R : ℝ))⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω,
          ‖gradient ceF
            (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2 ∂ceP) ∧
    (1 / (4 * η) < (R : ℝ) - 1 →
      1 / (16 * (R : ℝ) * η) < ((R : ℝ))⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω,
          ‖gradient ceF
            (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2 ∂ceP) := by
  have : IsProbabilityMeasure ceP := ceP_isProbabilityMeasure
  let gNormSq : ℕ → ℝ := fun r ↦
    ∫ ω, ‖gradient ceF (xAvg ceTauWorker 1 0 ceG ceXi ceMask (fun _ ↦ η) ceXInit r ω)‖ ^ 2 ∂ceP
  have hterm_ge : ∀ r : ℕ, (r : ℝ) * η ≤ 1 / 4 → (1 / 4 : ℝ) ≤ gNormSq r := by
    intro r hr
    refine le_trans (by simp) (integral_mono (integrable_const (1 / 4 : ℝ))
      (integrable_ce_grad_norm_sq η r) fun ω ↦ ?_)
    rw [ce_grad_norm_sq_eq, ceDeriv_def, div_pow, Real.sq_sqrt (by positivity)]
    have hdiff := ceScalar_sub_one_abs_le hη0 r ω
    have hu_ge : (5 / 8 : ℝ) ≤ ceScalar η r ω := by linarith [(abs_le.mp hdiff).1]
    have hsq : (1 : ℝ) ≤ 3 * (ceScalar η r ω) ^ 2 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hterm_nonneg : ∀ r : ℕ, 0 ≤ gNormSq r :=
    fun r ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  constructor
  · intro hsmall
    have hsum_ge : ∑ r ∈ Finset.range R, (1 / 4 : ℝ) ≤ ∑ r ∈ Finset.range R, gNormSq r := by
      refine Finset.sum_le_sum fun r hr ↦ hterm_ge r ?_
      rw [Finset.mem_range] at hr
      have hr_le : (r : ℝ) ≤ (R : ℝ) - 1 := by
        have : (r : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_pred_of_lt hr)
        rwa [Nat.cast_sub hR, Nat.cast_one] at this
      nlinarith [div_mul_cancel₀ (1 : ℝ) (by positivity : (4 * η) ≠ 0)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
    have hinv := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hR_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hR_pos.ne', one_mul] at hinv
  · intro hlarge
    let K1 : ℕ := Nat.floor (1 / (4 * η))
    have hK1_le : (K1 : ℝ) ≤ 1 / (4 * η) := Nat.floor_le (by positivity)
    have hK1_le_R : K1 + 1 ≤ R := by
      have hlt : K1 + 1 < R := by
        have : (K1 : ℝ) + 1 < (R : ℝ) := by linarith
        exact_mod_cast this
      exact hlt.le
    have hlt_K1 : 1 / (4 * η) < (K1 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsub_sum :
        ((K1 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ≤ ∑ r ∈ Finset.range (K1 + 1), gNormSq r := by
      calc
        ((K1 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) = ∑ _ ∈ Finset.range (K1 + 1), (1 / 4 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun r hr ↦ hterm_ge r ?_
      rw [Finset.mem_range] at hr
      have hr_le : (r : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hr
      have h1 : (r : ℝ) ≤ 1 / (4 * η) := hr_le.trans hK1_le
      nlinarith [div_mul_cancel₀ (1 : ℝ) (by positivity : (4 * η) ≠ 0)]
    have hfull_sum : ((K1 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ≤ ∑ r ∈ Finset.range R, gNormSq r :=
      hsub_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hK1_le_R) fun r _ _ ↦ hterm_nonneg r)
    have hstrict : 1 / (16 * η) < ((K1 + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) := by
      have hcast : ((K1 + 1 : ℕ) : ℝ) = (K1 : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have h1 : (1 / (4 * η)) * (1 / 4) < ((K1 : ℝ) + 1) * (1 / 4) := by linarith
      have h2 : 1 / (16 * η) = (1 / (4 * η)) * (1 / 4) := by ring
      linarith
    have hsum_gt : 1 / (16 * η) < ∑ r ∈ Finset.range R, gNormSq r :=
      lt_of_lt_of_le hstrict hfull_sum
    have hinv := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hR_pos)
    have hleft : (R : ℝ)⁻¹ * (1 / (16 * η)) = 1 / (16 * (R : ℝ) * η) := by ring
    rwa [hleft] at hinv

/-! ### Main refutation of the literal Corollary 4.2 statement -/

/-- Disproof of the literal `ε`-denominator round-complexity statement of Corollary 4.2
(`\label{corollary:time_complexity}`, `draft.tex:762-776`, `2203`, `2210`): for every constant
$c_R > 0$, the concrete 1D pseudo-Huber + Rademacher instance satisfies all assumptions of
Theorem 4.1 and the literal $c_R / \varepsilon$-type round lower bound for suitable
$\varepsilon > 0$ and $R \ge 1$, yet every admissible stepsize
$0 < \eta \le 1 / (8 L H_{\max})$ violates $\frac{1}{R}\sum_{r=0}^{R-1}
\mathbb{E}[\|\nabla f(\bar x^r)\|^2] \le \varepsilon$. -/
theorem literal_corollary_time_complexity_false (cR : ℝ) (hcR : 0 < cR) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ξ : Type) (_ : MeasurableSpace Ξ)
      (n d K M ζ : ℕ) (τWorker : Fin n → ℕ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar L : ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
      (σ G : ℝ) (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
      (x0 : EuclideanSpace ℝ (Fin d)) (α β ε : ℝ) (R : ℕ) (hKd : K ≤ d),
      IsWorkerTiming τWorker M ζ ∧
      1 ≤ K ∧
      0 < α ∧ 0 < β ∧
      complementFraction d K * (1 + α) * (1 + β) < 1 ∧
      IsLowerBoundedBy f fStar ∧
      IsLSmooth f L ∧
      AreSamplesAndMasksIndep P ξ S ∧
      IsRandKMaskSeq P hKd S ∧
      IsUnbiasedGrad P f g ξ ∧
      0 < σ ∧ HasBoundedVariance P f g ξ σ ∧
      HasBoundedSecondMoment P g ξ G ∧
      0 < ε ∧ 1 ≤ R ∧
      let H := totalLocalSteps τWorker M ζ
      let N := preCommSteps τWorker M
      let Q := overlapSteps τWorker ζ
      let q := complementFraction d K
      let c := q * (1 + α) * (1 + β)
      let B := q * (1 + β) * (1 + α⁻¹)
      let D := 1 + q / β
      let X := psiDrift H + (maxSteps H : ℝ) * ((B * sumSqSteps N + D * sumSqSteps Q) / (1 - c))
      let Δ := f x0 - fStar
      cR * (Δ * L * σ ^ 2 / ((n : ℝ) * ε * avgSteps H) +
        Δ * L * G * Real.sqrt X /
          (ε ^ (3 / 2 : ℝ) * avgSteps H * Real.sqrt ((n : ℝ) * avgSteps H)) +
        Δ * L * (maxSteps H : ℝ) / (ε * avgSteps H)) ≤ (R : ℝ) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 / (8 * L * (maxSteps H : ℝ)) →
        ε < ((R : ℝ))⁻¹ * ∑ r ∈ Finset.range R,
          ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ η) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P := by
  let C : ℝ := cR * (ceDelta * 1 * (1 / 2 : ℝ) ^ 2 / 1 + ceDelta * 1 * 1 / 1)
  have hC_pos : 0 < C := by
    have hΔ := ceDelta_gt_two_fifths
    positivity
  let ε : ℝ := min (1 / 8 : ℝ) (min C (1 / (100000 * C)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min hC_pos (by positivity))
  have hε_le_eighth : ε ≤ 1 / 8 := min_le_left _ _
  have hε_le_C : ε ≤ C := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_invC : ε ≤ 1 / (100000 * C) := (min_le_right _ _).trans (min_le_right _ _)
  let R : ℕ := max 1 (Nat.ceil (C / ε))
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have hC_div_ε_ge_one : 1 ≤ C / ε := (one_le_div hε_pos).mpr hε_le_C
  have hceil_ge_one : 1 ≤ Nat.ceil (C / ε) :=
    Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one hC_div_ε_ge_one)
  have hR_eq_ceil : R = Nat.ceil (C / ε) := max_eq_right hceil_ge_one
  have hR_ge_bound : C / ε ≤ (R : ℝ) := by
    rw [hR_eq_ceil]
    exact Nat.le_ceil (C / ε)
  have hR_lt_two : (R : ℝ) < 2 * C / ε := by
    rw [hR_eq_ceil]
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ C / ε)
    have hadd : C / ε + 1 ≤ 2 * C / ε := by
      linarith [show 2 * C / ε = C / ε + C / ε by ring]
    exact lt_of_lt_of_le hlt hadd
  refine ⟨ceOmega, inferInstance, ceP, ceP_isProbabilityMeasure, ℝ, inferInstance,
    1, 1, 1, 1, 0, ceTauWorker, ceF, ceFStar, ceL, ceG, ceSigma, ceGConst, ceXi, ceMask,
    ceX0, 1, 1, ε, R, le_rfl, ?_⟩
  refine ⟨ce_isWorkerTiming, le_rfl, one_pos, one_pos, ?_, ce_isLowerBoundedBy, ce_isLSmooth,
    ce_areSamplesAndMasksIndep, ce_isRandKMaskSeq, ce_isUnbiasedGrad, ?_, ce_hasBoundedVariance,
    ce_hasBoundedSecondMoment, hε_pos, hR_ge_one, ?_, ?_⟩
  · rw [ce_complementFraction_eq]
    norm_num
  · rw [ceSigma_def]
    norm_num
  · rw [ce_psiDrift_eq, ce_maxSteps_eq, ce_sumSqSteps_preComm, ce_sumSqSteps_overlap,
      ce_avgSteps_eq, ce_complementFraction_eq, ceL_def, ceSigma_def, ← ceDelta_def]
    have hX0 : (0 : ℝ) + ((1 : ℕ) : ℝ) *
        ((0 * (1 + 1) * (1 + (1 : ℝ)⁻¹) * 1 + (1 + 0 / (1 : ℝ)) * 0) /
          (1 - 0 * (1 + 1) * (1 + 1))) = 0 := by norm_num
    rw [hX0, Real.sqrt_zero, mul_zero, zero_div, add_zero]
    have hC_eq : cR * (ceDelta * 1 * (1 / 2 : ℝ) ^ 2 / (((1 : ℕ) : ℝ) * ε * 1) +
        ceDelta * 1 * ((1 : ℕ) : ℝ) / (ε * 1)) = C / ε := by
      dsimp [C]
      field_simp [hε_pos.ne']
      ring
    rw [hC_eq]
    exact hR_ge_bound
  · intro η hη0 hη_le
    rw [ce_maxSteps_eq, ceL_def] at hη_le
    have hη8 : η ≤ 1 / 8 := by simpa using hη_le
    have hx0_eq : (fun _ : Fin 1 ↦ ceX0) = ceXInit := funext fun _ ↦ rfl
    rw [hx0_eq]
    have hprefix := ce_prefix_avg_grad_sq_lower hη0 hR_ge_one
    by_cases hsmall : (R : ℝ) - 1 ≤ 1 / (4 * η)
    · have hge := hprefix.1 hsmall
      linarith
    · rw [not_le] at hsmall
      have hgt_inv := hprefix.2 hsmall
      by_cases hη_small : ε ≤ 1 / (16 * (R : ℝ) * η)
      · exact lt_of_le_of_lt hη_small hgt_inv
      · rw [not_le] at hη_small
        have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR_ge_one
        have h16Rη_pos : 0 < 16 * (R : ℝ) * η := by positivity
        have h1_lt : 1 < ε * (16 * (R : ℝ) * η) := (div_lt_iff₀ h16Rη_pos).mp hη_small
        have h16Rε_lt : 16 * (R : ℝ) * ε < 32 * C := by
          have hmul : 16 * (R : ℝ) * ε < 16 * (2 * C / ε) * ε := by nlinarith
          have heq : 16 * (2 * C / ε) * ε = 32 * C := by
            field_simp [hε_pos.ne']
            ring
          linarith
        have hη_gt : 1 / (32 * C) < η := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 32 * C)]
          nlinarith
        have hRη_gt : 1 / (32 * ε) < (R : ℝ) * η := by
          have h1 : (C / ε) * (1 / (32 * C)) < (R : ℝ) * η :=
            mul_lt_mul' hR_ge_bound hη_gt (by positivity) (by positivity)
          have heq : (C / ε) * (1 / (32 * C)) = 1 / (32 * ε) := by
            field_simp [hC_pos.ne', hε_pos.ne']
          linarith
        have hinv_Rη_lt : 1 / ((R : ℝ) * η) < 32 * ε := by
          rw [div_lt_iff₀ (mul_pos hR_pos hη0)]
          have h1 := mul_lt_mul_of_pos_left hRη_gt (by positivity : (0 : ℝ) < 32 * ε)
          have heq : 32 * ε * (1 / (32 * ε)) = 1 := by field_simp [hε_pos.ne']
          linarith
        have h55ε_le : 55 * ε ≤ η / 56 := by
          have h100k : 100000 * C * ε ≤ 1 := by
            rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 100000 * C), mul_comm] at hε_le_invC
          have h55 : 55 * (1792 * C) * ε ≤ 1 := by linarith
          have h1792 : 55 * ε ≤ 1 / (1792 * C) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1792 * C)]
            linarith
          have h56 : 1 / (1792 * C) < η / 56 := by
            rw [show 1 / (1792 * C) = (1 / (32 * C)) / 56 by ring]
            linarith
          linarith
        have hmain := ce_expected_avg_grad_sq_lower hη0 hη8 hR_ge_one
        linarith

/-- Negated universal form of the literal `ε`-denominator Corollary 4.2 statement: there is no
universal constant $c_R > 0$ making the literal bound valid across all valid setups and
stepsizes $0 < \eta \le 1 / (8 L H_{\max})$. -/
theorem not_literal_corollary_time_complexity :
    ¬ ∃ cR : ℝ, 0 < cR ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Ξ : Type) [MeasurableSpace Ξ]
        (n d K M ζ : ℕ) (τWorker : Fin n → ℕ)
        (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar L : ℝ)
        (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
        (σ G : ℝ) (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
        (x0 : EuclideanSpace ℝ (Fin d)) (α β ε : ℝ) (R : ℕ) (hKd : K ≤ d),
        IsWorkerTiming τWorker M ζ →
        1 ≤ K →
        0 < α → 0 < β →
        complementFraction d K * (1 + α) * (1 + β) < 1 →
        IsLowerBoundedBy f fStar →
        IsLSmooth f L →
        AreSamplesAndMasksIndep P ξ S →
        IsRandKMaskSeq P hKd S →
        IsUnbiasedGrad P f g ξ →
        0 ≤ σ → HasBoundedVariance P f g ξ σ →
        HasBoundedSecondMoment P g ξ G →
        0 < ε → 1 ≤ R →
        let H := totalLocalSteps τWorker M ζ
        let N := preCommSteps τWorker M
        let Q := overlapSteps τWorker ζ
        let q := complementFraction d K
        let c := q * (1 + α) * (1 + β)
        let B := q * (1 + β) * (1 + α⁻¹)
        let D := 1 + q / β
        let X := psiDrift H + (maxSteps H : ℝ) * ((B * sumSqSteps N + D * sumSqSteps Q) / (1 - c))
        let Δ := f x0 - fStar
        cR * (Δ * L * σ ^ 2 / ((n : ℝ) * ε * avgSteps H) +
          Δ * L * G * Real.sqrt X /
            (ε ^ (3 / 2 : ℝ) * avgSteps H * Real.sqrt ((n : ℝ) * avgSteps H)) +
          Δ * L * (maxSteps H : ℝ) / (ε * avgSteps H)) ≤ (R : ℝ) →
        ∃ η : ℝ, 0 < η ∧ η ≤ 1 / (8 * L * (maxSteps H : ℝ)) ∧
          ((R : ℝ))⁻¹ * ∑ r ∈ Finset.range R,
            ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ η) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
            ε := by
  rintro ⟨cR, hcR, hcor⟩
  obtain ⟨Ω, mΩ, P, hP, Ξ, mΞ, n, d, K, M, ζ, τWorker, f, fStar, L, g, σ, G, ξ, S, x0,
    α, β, ε, R, hKd, ht, hK, hα, hβ, hc, hlb, hsm, hind, hrk, hunb, hσ_pos, hvar, hmom,
    hε, hR, hbd, hbad⟩ := literal_corollary_time_complexity_false cR hcR
  obtain ⟨η, hη0, hη_le, hle⟩ :=
    hcor Ω P Ξ n d K M ζ τWorker f fStar L g σ G ξ S x0 α β ε R hKd ht hK hα hβ hc hlb hsm
      hind hrk hunb hσ_pos.le hvar hmom hε hR hbd
  exact (not_le_of_gt (hbad η hη0 hη_le)) hle

end Papers.arxiv_2605_20866
