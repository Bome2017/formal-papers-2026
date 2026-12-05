module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_08783.HolderClasses
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Homoskedastic Regression Model, Sample Law, and Conditional Moments

Formalizes the nonparametric homoskedastic regression parameter class `Theta(β_b, β_g, d)` from
Section 2 of Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`), the i.i.d. joint
sample law `jointSampleLaw` as a `compProd` of the `n`-fold design product law and the conditional
error product Markov kernel, conditional expectations and variances given the design, the
conditional MSE Pythagoras decomposition, clipping to `[vMin, vMax]`, the HOIF density-regularity
threshold `betaStar` (`eq:robins-density-threshold`), the HOIF specialization identity
(`m.tex:239, 715`), and joint non-vacuity of `InTheta`.

## Main declarations

* `Papers.«arxiv-2609.08783».ModelConstants`, `RegressionParam`, `InTheta`, `ErrorMomentsAt`:
  model constants, parameter tuple `(p, f, σ², Q)`, moment predicate, and conditions (i)--(iii).
* `Papers.«arxiv-2609.08783».designMeasure`, `designPiMeasure`, `errorPiKernel`,
  `jointSampleLaw`: design law, conditional error product kernel, and joint sample measure.
* `Papers.«arxiv-2609.08783».SampleSpace`, `condExpGivenX`, `condVarGivenX`: sample space and
  design-conditioned expectation/variance operators, paired with `condExp_fst_ae_eq_condExpGivenX`
  and `integral_sub_sq_eq_condExp_pythagoras`.
* `Papers.«arxiv-2609.08783».betaStar`, `hoif_covariance_specialization`,
  `exists_mem_inTheta`, `exists_modelConstants_lowReg`, `exists_modelConstants_highReg`: threshold
  `β_g^⋆`, HOIF specialization, and unconditional joint non-vacuity witnesses.

## Source correspondence

* `m.tex`, Section 2 (`sec:model`, lines 205--250, `eq:robins-density-threshold`) and Section 4
  (`m.tex:715`): parameter class `Θ(β_b, β_g, d)`, threshold `β_g^⋆`, and HOIF covariance
  specialization.
* `m.tex`, Appendix A.5 (lines 1650--1660): conditional MSE Pythagoras decomposition.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Model constants and parameter class `Θ(β_b, β_g, d)` -/

/-- Fixed model constants `(d, U, β_b, β_g, L, pMin, pMax, vMin, vMax, M4)` from
`m.tex:189, 207--215`. -/
structure ModelConstants where
  /-- Ambient covariate dimension `d`. -/
  d : ℕ
  /-- Ambient open domain `U ⊇ [0, 1]^d` on which extensions are defined. -/
  U : Set (EuclideanSpace ℝ (Fin d))
  /-- Smoothness exponent `β_b > 1` of the regression function `f`. -/
  β_b : ℝ
  /-- Smoothness exponent `β_g > 0` of the design density `p`. -/
  β_g : ℝ
  /-- Common Hölder norm bound `L ≥ 1` on `U`. -/
  L : ℝ
  /-- Uniform lower density bound `0 < pMin < 1` on `[0, 1]^d`. -/
  pMin : ℝ
  /-- Uniform upper density bound `1 < pMax` on `[0, 1]^d`. -/
  pMax : ℝ
  /-- Lower variance bound `0 < vMin`. -/
  vMin : ℝ
  /-- Upper variance bound `vMin ≤ vMax`. -/
  vMax : ℝ
  /-- Uniform fourth-moment bound `M4 > vMax²`. -/
  M4 : ℝ
  isOpen_U : IsOpen U
  unitCube_subset_U : unitCube d ⊆ U
  one_lt_βb : 1 < β_b
  zero_lt_βg : 0 < β_g
  one_le_L : 1 ≤ L
  zero_lt_pMin : 0 < pMin
  pMin_lt_one : pMin < 1
  one_lt_pMax : 1 < pMax
  zero_lt_vMin : 0 < vMin
  vMin_le_vMax : vMin ≤ vMax
  vMax_sq_lt_M4 : vMax ^ 2 < M4

lemma ModelConstants.zero_lt_L (c : ModelConstants) : 0 < c.L :=
  lt_of_lt_of_le zero_lt_one c.one_le_L

lemma ModelConstants.pMin_lt_pMax (c : ModelConstants) : c.pMin < c.pMax :=
  lt_trans c.pMin_lt_one c.one_lt_pMax

lemma ModelConstants.zero_lt_M4 (c : ModelConstants) : 0 < c.M4 :=
  lt_of_le_of_lt (sq_nonneg _) c.vMax_sq_lt_M4

/-- Model parameter `θ = (p, f, σ², Q)` consisting of a measurable design density `p`,
measurable regression function `f`, variance `σ²`, and conditional error Markov kernel `Q`. -/
structure RegressionParam (d : ℕ) where
  /-- Design density `p : E^d → ℝ`. -/
  p : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Regression function `f : E^d → ℝ`. -/
  f : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Homoskedastic conditional error variance `σ²`. -/
  sigmaSq : ℝ
  /-- Conditional error Markov kernel `x ↦ Q_x`. -/
  Q : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ
  isMarkovKernel_Q : ProbabilityTheory.IsMarkovKernel Q
  measurable_p : Measurable p
  measurable_f : Measurable f

/-- The design distribution `P_X(dx) = p(x) dx` restricted to `[0, 1]^d`. -/
noncomputable def designMeasure {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d)).withDensity
    fun x => ENNReal.ofReal (p x)

lemma designMeasure_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    designMeasure p =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d)).withDensity
        fun x => ENNReal.ofReal (p x) := by rfl

/-- Pointwise moment conditions (iii) on the conditional error law `Q_x`, including fourth-moment
integrability to guard against Bochner totalization defaults. -/
def ErrorMomentsAt {d : ℕ} (M4 sigmaSq : ℝ)
    (Q : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∫ u, u ∂(Q x) = 0) ∧
  (∫ u, u ^ 2 ∂(Q x) = sigmaSq) ∧
  Integrable (fun u : ℝ => u ^ 4) (Q x) ∧
  (∫ u, u ^ 4 ∂(Q x) ≤ M4)

lemma ErrorMomentsAt_def {d : ℕ} (M4 sigmaSq : ℝ)
    (Q : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ErrorMomentsAt M4 sigmaSq Q x ↔
      (∫ u, u ∂(Q x) = 0) ∧
      (∫ u, u ^ 2 ∂(Q x) = sigmaSq) ∧
      Integrable (fun u : ℝ => u ^ 4) (Q x) ∧
      (∫ u, u ^ 4 ∂(Q x) ≤ M4) := by rfl

/-- Parameter membership `θ ∈ Θ(β_b, β_g, d)` from conditions (i)--(iii) (`m.tex:217--229`). -/
def InTheta (c : ModelConstants) (θ : RegressionParam c.d) : Prop :=
  (∃ pExt ∈ HolderBall c.β_g c.L c.U,
    (∀ x ∈ unitCube c.d, θ.p x = pExt x) ∧
    (∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin c.d))).restrict (unitCube c.d)),
      c.pMin ≤ θ.p x ∧ θ.p x ≤ c.pMax) ∧
    (∫ x in unitCube c.d, θ.p x = 1)) ∧
  (∃ fExt ∈ HolderBall c.β_b c.L c.U, ∀ x ∈ unitCube c.d, θ.f x = fExt x) ∧
  (c.vMin ≤ θ.sigmaSq ∧ θ.sigmaSq ≤ c.vMax ∧
    ∀ᵐ x ∂(designMeasure θ.p), ErrorMomentsAt c.M4 θ.sigmaSq θ.Q x)

lemma InTheta_def (c : ModelConstants) (θ : RegressionParam c.d) :
    InTheta c θ ↔
      (∃ pExt ∈ HolderBall c.β_g c.L c.U,
        (∀ x ∈ unitCube c.d, θ.p x = pExt x) ∧
        (∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin c.d))).restrict (unitCube c.d)),
          c.pMin ≤ θ.p x ∧ θ.p x ≤ c.pMax) ∧
        (∫ x in unitCube c.d, θ.p x = 1)) ∧
      (∃ fExt ∈ HolderBall c.β_b c.L c.U, ∀ x ∈ unitCube c.d, θ.f x = fExt x) ∧
      (c.vMin ≤ θ.sigmaSq ∧ θ.sigmaSq ≤ c.vMax ∧
        ∀ᵐ x ∂(designMeasure θ.p), ErrorMomentsAt c.M4 θ.sigmaSq θ.Q x) := by rfl

lemma abs_f_le_of_inTheta {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) {x : EuclideanSpace ℝ (Fin c.d)} (hx : x ∈ unitCube c.d) :
    |θ.f x| ≤ c.L := by
  rcases hθ.2.1 with ⟨fExt, hfExt, hEq⟩
  rw [hEq x hx]
  exact abs_le_of_memHolderBall hfExt (c.unitCube_subset_U hx)

/-- Because `p` agrees on `[0, 1]^d` with a continuous extension in `ℋ^{β_g}(L; U)`, the a.e.
density bounds `pMin ≤ p ≤ pMax` hold pointwise everywhere on `[0, 1]^d` (`m.tex:230`). -/
theorem p_bounds_on_unitCube_of_inTheta {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) {x : EuclideanSpace ℝ (Fin c.d)} (hx : x ∈ unitCube c.d) :
    c.pMin ≤ θ.p x ∧ θ.p x ≤ c.pMax := by
  rcases hθ.1 with ⟨pExt, hpExt, hpEq, hae, _⟩
  have hpExt_cont : ContinuousOn pExt c.U :=
    (mem_holderBall_iff.mp hpExt).contDiffOn.continuousOn
  have hpExt_cube : ContinuousOn pExt (unitCube c.d) := hpExt_cont.mono c.unitCube_subset_U
  have hopen_bounds : ∀ y ∈ openUnitCube c.d, c.pMin ≤ pExt y ∧ pExt y ≤ c.pMax := by
    intro y hy
    by_contra hnot
    let S : Set (EuclideanSpace ℝ (Fin c.d)) :=
      {z ∈ openUnitCube c.d | ¬ (c.pMin ≤ pExt z ∧ pExt z ≤ c.pMax)}
    have hS_open : IsOpen S := by
      let W : Set c.U := (c.U.domRestrict pExt) ⁻¹' (Set.Icc c.pMin c.pMax)ᶜ
      have hW : IsOpen W := isClosed_Icc.isOpen_compl.preimage
        (continuousOn_iff_continuous_domRestrict.mp hpExt_cont)
      have hV : IsOpen ((Subtype.val : c.U → EuclideanSpace ℝ (Fin c.d)) '' W) :=
        c.isOpen_U.isOpenMap_subtype_val W hW
      have hS_eq : S = openUnitCube c.d ∩
          ((Subtype.val : c.U → EuclideanSpace ℝ (Fin c.d)) '' W) := by
        ext z
        simp only [S, W, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, Set.mem_preimage,
          Set.mem_compl_iff, Set.mem_Icc, Subtype.exists, Set.domRestrict_apply, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨hz1, hz2⟩ =>
            ⟨hz1, c.unitCube_subset_U (openUnitCube_subset_unitCube _ hz1), hz2⟩,
          fun ⟨hz1, _, hz2⟩ => ⟨hz1, hz2⟩⟩
      rw [hS_eq]
      exact (isOpen_openUnitCube c.d).inter hV
    have hS_pos : 0 < volume S := hS_open.measure_pos volume ⟨y, hy, hnot⟩
    have hS_sub : S ⊆ unitCube c.d := fun z hz => openUnitCube_subset_unitCube _ hz.1
    have hS_res : 0 < (volume.restrict (unitCube c.d)) S := by
      rw [Measure.restrict_apply hS_open.measurableSet, Set.inter_eq_left.mpr hS_sub]
      exact hS_pos
    have hnull :
        (volume.restrict (unitCube c.d)) {z | ¬ (c.pMin ≤ θ.p z ∧ θ.p z ≤ c.pMax)} = 0 :=
      ae_iff.mp hae
    have hsub_null : S ⊆ {z | ¬ (c.pMin ≤ θ.p z ∧ θ.p z ≤ c.pMax)} := by
      intro z hz
      change ¬ (c.pMin ≤ θ.p z ∧ θ.p z ≤ c.pMax)
      rw [hpEq z (hS_sub hz)]
      exact hz.2
    have hle0 : (volume.restrict (unitCube c.d)) S ≤ 0 := (measure_mono hsub_null).trans_eq hnull
    exact (lt_irrefl 0) (lt_of_lt_of_le hS_res hle0)
  have hclosure : unitCube c.d = closure (openUnitCube c.d) := by
    refine Set.Subset.antisymm ?_ ((isClosed_unitCube c.d).closure_subset_iff.mpr
      (openUnitCube_subset_unitCube c.d))
    intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (Real.sqrt (c.d + 1) + 1))
    have hδ_pos : 0 < δ := by positivity
    let w : EuclideanSpace ℝ (Fin c.d) :=
      WithLp.toLp 2 (fun j => (1 - δ) * z j + δ * (1 / 2))
    refine ⟨w, mem_openUnitCube_iff.mpr fun j => ?_, ?_⟩
    · have hzj := mem_unitCube_iff.mp hz j
      have hδ_lt1 : δ ≤ 1 / 2 := min_le_left _ _
      simp only [w]
      exact ⟨by nlinarith [hzj.1, hδ_pos, hδ_lt1], by nlinarith [hzj.2, hδ_pos, hδ_lt1]⟩
    · rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ j : Fin c.d, ‖(z - w) j‖ ^ 2 ≤ (c.d : ℝ) * δ ^ 2 := by
        calc
          ∑ j : Fin c.d, ‖(z - w) j‖ ^ 2
              = ∑ j : Fin c.d, (δ * (z j - 1 / 2)) ^ 2 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have hj : (z - w) j = δ * (z j - 1 / 2) := by
                  simp only [PiLp.sub_apply, w]
                  ring
                rw [hj, Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ _j : Fin c.d, δ ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hzj := mem_unitCube_iff.mp hz j
              have hhalf : |z j - 1 / 2| ≤ 1 / 2 :=
                abs_sub_le_iff.mpr ⟨by linarith [hzj.2], by linarith [hzj.1]⟩
              have hsq1 : (z j - 1 / 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hhalf]
              rw [mul_pow]
              exact mul_le_of_le_one_right (sq_nonneg δ) hsq1
          _ = (c.d : ℝ) * δ ^ 2 := by simp
      have hd_lt : Real.sqrt c.d < Real.sqrt (c.d + 1) :=
        Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by linarith)
      have hs_pos : 0 < Real.sqrt (c.d + 1) := Real.sqrt_pos.mpr (by positivity)
      calc
        Real.sqrt (∑ j : Fin c.d, ‖(z - w) j‖ ^ 2)
            ≤ Real.sqrt ((c.d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt c.d * δ := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ_pos.le]
        _ < Real.sqrt (c.d + 1) * δ := mul_lt_mul_of_pos_right hd_lt hδ_pos
        _ ≤ Real.sqrt (c.d + 1) * (ε / (Real.sqrt (c.d + 1) + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hs_pos.le
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
            nlinarith
  have hmem_cl : x ∈ closure (openUnitCube c.d) := hclosure ▸ hx
  have hwithin : ContinuousWithinAt pExt (openUnitCube c.d) x :=
    (hpExt_cube x hx).mono (openUnitCube_subset_unitCube c.d)
  have hx_mem : pExt x ∈ closure (Set.Icc c.pMin c.pMax) := by
    have hnb : (𝓝[openUnitCube c.d] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    exact mem_closure_of_tendsto hwithin
      (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall hopen_bounds))
  rw [isClosed_Icc.closure_eq] at hx_mem
  rw [hpEq x hx]
  exact hx_mem

lemma isProbabilityMeasure_designMeasure_of_inTheta {c : ModelConstants}
    {θ : RegressionParam c.d} (hθ : InTheta c θ) :
    IsProbabilityMeasure (designMeasure θ.p) := by
  refine ⟨?_⟩
  rw [designMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rcases hθ.1 with ⟨_, _, _, hae, hint⟩
  have hnonneg : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin c.d))).restrict (unitCube c.d)),
      0 ≤ θ.p x := hae.mono fun _ hx => c.zero_lt_pMin.le.trans hx.1
  have hint_pos : IntegrableOn θ.p (unitCube c.d) volume := by
    refine IntegrableOn.mono_set ?_ Subset.rfl
    have hfin : (volume.restrict (unitCube c.d)) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ, volume_unitCube]
      exact ENNReal.one_lt_top
    have : IsFiniteMeasure (volume.restrict (unitCube c.d)) := ⟨hfin⟩
    exact Integrable.of_mem_Icc (-c.pMax) c.pMax θ.measurable_p.aemeasurable
      (hae.mono fun _ hx => ⟨by linarith [c.zero_lt_pMin, hx.1], hx.2⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pos hnonneg, hint, ENNReal.ofReal_one]

lemma ae_mem_unitCube_designMeasure {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ᵐ x ∂(designMeasure p), x ∈ unitCube d := by
  rw [designMeasure_def, ae_iff]
  change ((volume.restrict (unitCube d)).withDensity fun x => ENNReal.ofReal (p x))
    (unitCube d)ᶜ = 0
  rw [withDensity_apply _ (measurableSet_unitCube d).compl]
  have hrest : (volume.restrict (unitCube d)) (unitCube d)ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_unitCube d).compl]
    simp
  rw [setLIntegral_measure_zero _ _ hrest]

/-! ### 2. Product sample space, conditional error Markov kernel, and `compProd` law -/

/-- Joint sample space `([0,1]^d)^n × ℝ^n` for `(X, ε)`. -/
abbrev SampleSpace (d n : ℕ) : Type :=
  (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ)

private def consMeasurableEquiv (n : ℕ) (γ : Type*) [MeasurableSpace γ] :
    (Fin (n + 1) → γ) ≃ᵐ γ × (Fin n → γ) where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by ext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := by ext <;> rfl
  measurable_toFun := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ)
  measurable_invFun := measurable_pi_iff.mpr fun i =>
    Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i

/-- `n`-fold i.i.d. design product measure `P_X^{⊗ n}`. -/
noncomputable def designPiMeasure {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n => designMeasure p

lemma designPiMeasure_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    designPiMeasure p n = Measure.pi fun _ : Fin n => designMeasure p := by rfl

/-- `n`-fold conditional error product kernel `x ↦ ∏_{i ∈ Fin n} Q(x i)`. -/
noncomputable def errorPiKernel {d : ℕ}
    (Q : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ) :
    ∀ n : ℕ, ProbabilityTheory.Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (Fin n → ℝ)
  | 0 => ProbabilityTheory.Kernel.const (Fin 0 → EuclideanSpace ℝ (Fin d))
      (Measure.dirac fun i => i.elim0)
  | n + 1 =>
      let eX := consMeasurableEquiv n (EuclideanSpace ℝ (Fin d))
      let eE := consMeasurableEquiv n ℝ
      (((Q ∥ₖ errorPiKernel Q n).comap eX eX.measurable).map eE.symm)

theorem isMarkovKernel_errorPiKernel {d : ℕ}
    (Q : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ)
    (hQ : ProbabilityTheory.IsMarkovKernel Q) :
    ∀ n : ℕ, ProbabilityTheory.IsMarkovKernel (errorPiKernel Q n)
  | 0 => by
      rw [errorPiKernel]
      infer_instance
  | n + 1 => by
      have : ProbabilityTheory.IsMarkovKernel Q := hQ
      have : ProbabilityTheory.IsMarkovKernel (errorPiKernel Q n) :=
        isMarkovKernel_errorPiKernel Q hQ n
      have hmeas : Measurable ⇑(consMeasurableEquiv n ℝ).symm :=
        (consMeasurableEquiv n ℝ).symm.measurable
      rw [errorPiKernel]
      exact ⟨fun x => by
        rw [ProbabilityTheory.Kernel.map_apply _ hmeas]
        infer_instance⟩

theorem errorPiKernel_apply {d : ℕ}
    (Q : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) ℝ)
    (hQ : ProbabilityTheory.IsMarkovKernel Q) :
    ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      errorPiKernel Q n x = Measure.pi fun i : Fin n => Q (x i)
  | 0, x => by
      rw [errorPiKernel, ProbabilityTheory.Kernel.const_apply]
      refine (Measure.pi_eq fun s _ => ?_).symm
      have hmem : (fun i : Fin 0 => i.elim0) ∈ Set.univ.pi s := fun i _ => i.elim0
      simp [Measure.dirac_apply_of_mem hmem]
  | n + 1, x => by
      have : ProbabilityTheory.IsMarkovKernel Q := hQ
      have : ProbabilityTheory.IsMarkovKernel (errorPiKernel Q n) :=
        isMarkovKernel_errorPiKernel Q hQ n
      have ih := errorPiKernel_apply Q hQ n
      refine (Measure.pi_eq fun s hs => ?_).symm
      have hm_symm : Measurable ⇑(consMeasurableEquiv n ℝ).symm :=
        (consMeasurableEquiv n ℝ).symm.measurable
      rw [errorPiKernel,
        ProbabilityTheory.Kernel.map_apply' _ hm_symm _ (MeasurableSet.univ_pi hs),
        ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.parallelComp_apply]
      have hpre : ((consMeasurableEquiv n ℝ).symm) ⁻¹' (Set.univ.pi s) =
          s 0 ×ˢ Set.univ.pi (fun i : Fin n => s i.succ) := by
        ext ⟨u, v⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
          consMeasurableEquiv]
        exact ⟨fun h => ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩,
          fun ⟨h0, hrest⟩ => Fin.cases (by simpa using h0) (fun i => by simpa using hrest i)⟩
      rw [hpre, Measure.prod_prod]
      dsimp only [consMeasurableEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [ih (fun i => x i.succ), Measure.pi_pi, Fin.prod_univ_succ]

/-- Joint distribution `P_θ = P_X^{⊗ n} ⊗ₘ Q^{⊗ n}` on `SampleSpace d n`. -/
noncomputable def jointSampleLaw {d : ℕ} (θ : RegressionParam d) (n : ℕ) :
    Measure (SampleSpace d n) :=
  (designPiMeasure θ.p n) ⊗ₘ (errorPiKernel θ.Q n)

lemma jointSampleLaw_def {d : ℕ} (θ : RegressionParam d) (n : ℕ) :
    jointSampleLaw θ n = (designPiMeasure θ.p n) ⊗ₘ (errorPiKernel θ.Q n) := by rfl

theorem isProbabilityMeasure_jointSampleLaw_of_inTheta {c : ModelConstants}
    {θ : RegressionParam c.d} (hθ : InTheta c θ) (n : ℕ) :
    IsProbabilityMeasure (jointSampleLaw θ n) := by
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ.Q n) :=
    isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by
    rw [designPiMeasure]; infer_instance
  rw [jointSampleLaw]
  infer_instance

theorem ae_mem_unitCube_and_errorMomentsAt_of_inTheta {c : ModelConstants}
    {θ : RegressionParam c.d} (hθ : InTheta c θ) (n : ℕ) :
    ∀ᵐ x ∂(designPiMeasure θ.p n),
      (∀ i : Fin n, x i ∈ unitCube c.d) ∧
      (∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) := by
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have h1 : ∀ i : Fin n, ∀ᵐ x ∂(designPiMeasure θ.p n), x i ∈ unitCube c.d := fun i =>
    (measurePreserving_eval (fun _ : Fin n => designMeasure θ.p) i).quasiMeasurePreserving.ae
      (ae_mem_unitCube_designMeasure θ.p)
  have h2 : ∀ i : Fin n, ∀ᵐ x ∂(designPiMeasure θ.p n),
      ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i) := fun i =>
    (measurePreserving_eval (fun _ : Fin n => designMeasure θ.p) i).quasiMeasurePreserving.ae
      hθ.2.2.2.2
  exact (ae_all_iff.mpr h1).and (ae_all_iff.mpr h2)

/-! ### 3. Conditional expectation, variance, and quadratic risk decompositions -/

/-- The design `σ`-algebra generated by `X = Prod.fst : SampleSpace d n → (Fin n → E d)`. -/
abbrev designSigmaAlgebra (d n : ℕ) : MeasurableSpace (SampleSpace d n) :=
  MeasurableSpace.comap Prod.fst inferInstance

lemma designSigmaAlgebra_le (d n : ℕ) :
    designSigmaAlgebra d n ≤ (inferInstance : MeasurableSpace (SampleSpace d n)) :=
  MeasurableSpace.comap_le_iff_le_map.mpr measurable_fst

/-- Fiberwise conditional expectation `E[F(X, ε) | X = x]` under `errorPiKernel`. -/
noncomputable def condExpGivenX {d n : ℕ} (θ : RegressionParam d)
    (F : SampleSpace d n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ε, F (x, ε) ∂(errorPiKernel θ.Q n x)

lemma condExpGivenX_def {d n : ℕ} (θ : RegressionParam d)
    (F : SampleSpace d n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    condExpGivenX θ F x = ∫ ε, F (x, ε) ∂(errorPiKernel θ.Q n x) := by rfl

/-- Fiberwise conditional variance `Var(F(X, ε) | X = x)` under `errorPiKernel`. -/
noncomputable def condVarGivenX {d n : ℕ} (θ : RegressionParam d)
    (F : SampleSpace d n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ε, (F (x, ε) - condExpGivenX θ F x) ^ 2 ∂(errorPiKernel θ.Q n x)

lemma condVarGivenX_def {d n : ℕ} (θ : RegressionParam d)
    (F : SampleSpace d n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    condVarGivenX θ F x =
      ∫ ε, (F (x, ε) - condExpGivenX θ F x) ^ 2 ∂(errorPiKernel θ.Q n x) := by rfl

theorem integral_jointSampleLaw_eq {d n : ℕ} (θ : RegressionParam d)
    {F : SampleSpace d n → ℝ} (hF : Integrable F (jointSampleLaw θ n))
    [SFinite (designPiMeasure θ.p n)] :
    ∫ ω, F ω ∂(jointSampleLaw θ n) =
      ∫ x, condExpGivenX θ F x ∂(designPiMeasure θ.p n) := by
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ.Q n) :=
    isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n
  exact Measure.integral_compProd hF

theorem condExp_fst_ae_eq_condExpGivenX {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) (n : ℕ) {F : SampleSpace c.d n → ℝ}
    (hF : Integrable F (jointSampleLaw θ n)) (hm : Measurable F) :
    (jointSampleLaw θ n)[F | designSigmaAlgebra c.d n] =ᵐ[jointSampleLaw θ n]
      fun ω => condExpGivenX θ F ω.1 := by
  have : IsProbabilityMeasure (jointSampleLaw θ n) :=
    isProbabilityMeasure_jointSampleLaw_of_inTheta hθ n
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by
    rw [designPiMeasure]; infer_instance
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ.Q n) :=
    isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n
  have hcond_sm : StronglyMeasurable (condExpGivenX θ F) :=
    hm.stronglyMeasurable.integral_kernel_prod_right'
  have hfst_m : Measurable[designSigmaAlgebra c.d n]
      (Prod.fst : SampleSpace c.d n → Fin n → EuclideanSpace ℝ (Fin c.d)) :=
    measurable_iff_comap_le.mpr le_rfl
  have hg_sm : StronglyMeasurable[designSigmaAlgebra c.d n]
      (fun ω : SampleSpace c.d n => condExpGivenX θ F ω.1) :=
    (hcond_sm.measurable.comp hfst_m).stronglyMeasurable
  have hg_int_base : Integrable (condExpGivenX θ F) (designPiMeasure θ.p n) :=
    hF.integral_compProd
  have hmap : Measure.map Prod.fst (jointSampleLaw θ n) = designPiMeasure θ.p n := by
    change (jointSampleLaw θ n).fst = designPiMeasure θ.p n
    exact Measure.fst_compProd (designPiMeasure θ.p n) (errorPiKernel θ.Q n)
  have hint_all : Integrable (fun ω : SampleSpace c.d n => condExpGivenX θ F ω.1)
      (jointSampleLaw θ n) := by
    have heq : (fun ω : SampleSpace c.d n => condExpGivenX θ F ω.1) =
        condExpGivenX θ F ∘ Prod.fst := rfl
    rw [heq, ← integrable_map_measure hcond_sm.aestronglyMeasurable measurable_fst.aemeasurable,
      hmap]
    exact hg_int_base
  refine (ae_eq_condExp_of_forall_setIntegral_eq (designSigmaAlgebra_le c.d n) hF
    (fun s _ _ => hint_all.integrableOn) (fun s hs _ => ?_)
    hg_sm.aestronglyMeasurable).symm
  rcases hs with ⟨t, ht, rfl⟩
  have hpre : Prod.fst ⁻¹' t = t ×ˢ (Set.univ : Set (Fin n → ℝ)) := by ext ⟨_, _⟩; simp
  rw [hpre, jointSampleLaw, Measure.setIntegral_compProd ht MeasurableSet.univ hF.integrableOn,
    Measure.setIntegral_compProd ht MeasurableSet.univ hint_all.integrableOn]
  refine setIntegral_congr_fun ht fun x _ => ?_
  simp [condExpGivenX]

theorem condMSE_eq_condVar_add_condBias_sq {d n : ℕ} (θ : RegressionParam d)
    (F : SampleSpace d n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (v : ℝ)
    (hF : MemLp (fun ε => F (x, ε)) 2 (errorPiKernel θ.Q n x)) :
    ∫ ε, (F (x, ε) - v) ^ 2 ∂(errorPiKernel θ.Q n x) =
      condVarGivenX θ F x + (condExpGivenX θ F x - v) ^ 2 := by
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ.Q n) :=
    isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n
  set m : ℝ := condExpGivenX θ F x
  have h1 : Integrable (fun ε => (F (x, ε) - m) ^ 2) (errorPiKernel θ.Q n x) :=
    (hF.sub (memLp_const m)).integrable_sq
  have h2 : Integrable (fun ε => 2 * (m - v) * (F (x, ε) - m)) (errorPiKernel θ.Q n x) :=
    ((hF.integrable one_le_two).sub (integrable_const m)).const_mul _
  have h3 : Integrable (fun _ : Fin n → ℝ => (m - v) ^ 2) (errorPiKernel θ.Q n x) :=
    integrable_const _
  calc
    ∫ ε, (F (x, ε) - v) ^ 2 ∂(errorPiKernel θ.Q n x)
        = ∫ ε, ((F (x, ε) - m) ^ 2 + 2 * (m - v) * (F (x, ε) - m) + (m - v) ^ 2)
            ∂(errorPiKernel θ.Q n x) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ε => ?_); ring
    _ = (∫ ε, ((F (x, ε) - m) ^ 2 + 2 * (m - v) * (F (x, ε) - m))
            ∂(errorPiKernel θ.Q n x)) +
          ∫ ε, (m - v) ^ 2 ∂(errorPiKernel θ.Q n x) := integral_add (h1.add h2) h3
    _ = (∫ ε, (F (x, ε) - m) ^ 2 ∂(errorPiKernel θ.Q n x) +
          ∫ ε, 2 * (m - v) * (F (x, ε) - m) ∂(errorPiKernel θ.Q n x)) + (m - v) ^ 2 := by
          rw [integral_add h1 h2, integral_const, probReal_univ, one_smul]
    _ = condVarGivenX θ F x + (m - v) ^ 2 := by
          rw [integral_const_mul, integral_sub (hF.integrable one_le_two) (integrable_const m),
            integral_const, probReal_univ, one_smul]
          simp [m, condExpGivenX, condVarGivenX]

theorem integral_sub_sq_eq_condExp_pythagoras {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : MemLp Z 2 μ) (σSq : ℝ) :
    ∫ ω, (Z ω - σSq) ^ 2 ∂μ =
      ∫ ω, (Var[Z; μ | m]) ω ∂μ + ∫ ω, ((μ[Z | m]) ω - σSq) ^ 2 ∂μ := by
  have hvar : Var[Z; μ] = ∫ ω, (Z ω - μ[Z]) ^ 2 ∂μ :=
    variance_eq_integral hZ.aestronglyMeasurable.aemeasurable
  have hsub : ∫ ω, (Z ω - σSq) ^ 2 ∂μ = Var[Z; μ] + (μ[Z] - σSq) ^ 2 := by
    have h1 : Integrable (fun ω => (Z ω - μ[Z]) ^ 2) μ :=
      (hZ.sub (memLp_const (μ[Z]))).integrable_sq
    have h2 : Integrable (fun ω => 2 * (μ[Z] - σSq) * (Z ω - μ[Z])) μ :=
      ((hZ.integrable one_le_two).sub (integrable_const _)).const_mul _
    have h12 : Integrable
        (fun ω => (Z ω - μ[Z]) ^ 2 + 2 * (μ[Z] - σSq) * (Z ω - μ[Z])) μ := h1.add h2
    calc
      ∫ ω, (Z ω - σSq) ^ 2 ∂μ
          = ∫ ω, ((Z ω - μ[Z]) ^ 2 + 2 * (μ[Z] - σSq) * (Z ω - μ[Z]) +
              (μ[Z] - σSq) ^ 2) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_); ring
      _ = (∫ ω, (Z ω - μ[Z]) ^ 2 ∂μ + ∫ ω, 2 * (μ[Z] - σSq) * (Z ω - μ[Z]) ∂μ) +
            (μ[Z] - σSq) ^ 2 := by
            rw [integral_add h12 (integrable_const _), integral_add h1 h2,
              integral_const, probReal_univ, one_smul]
      _ = Var[Z; μ] + (μ[Z] - σSq) ^ 2 := by
            rw [integral_const_mul, integral_sub (hZ.integrable one_le_two) (integrable_const _),
              integral_const, probReal_univ, one_smul, hvar]
            simp
  have hsub_cond : ∫ ω, ((μ[Z | m]) ω - σSq) ^ 2 ∂μ =
      Var[μ[Z | m]; μ] + (μ[Z] - σSq) ^ 2 := by
    have hZc : MemLp (μ[Z | m]) 2 μ := hZ.condExp one_le_two
    have hvarc : Var[μ[Z | m]; μ] = ∫ ω, ((μ[Z | m]) ω - μ[μ[Z | m]]) ^ 2 ∂μ :=
      variance_eq_integral hZc.aestronglyMeasurable.aemeasurable
    have h1 : Integrable (fun ω => ((μ[Z | m]) ω - μ[μ[Z | m]]) ^ 2) μ :=
      (hZc.sub (memLp_const _)).integrable_sq
    have h2 : Integrable (fun ω => 2 * (μ[μ[Z | m]] - σSq) * ((μ[Z | m]) ω - μ[μ[Z | m]])) μ :=
      ((hZc.integrable one_le_two).sub (integrable_const _)).const_mul _
    have h12 : Integrable (fun ω =>
        ((μ[Z | m]) ω - μ[μ[Z | m]]) ^ 2 +
          2 * (μ[μ[Z | m]] - σSq) * ((μ[Z | m]) ω - μ[μ[Z | m]])) μ := h1.add h2
    calc
      ∫ ω, ((μ[Z | m]) ω - σSq) ^ 2 ∂μ
          = ∫ ω, (((μ[Z | m]) ω - μ[μ[Z | m]]) ^ 2 +
              2 * (μ[μ[Z | m]] - σSq) * ((μ[Z | m]) ω - μ[μ[Z | m]]) +
              (μ[μ[Z | m]] - σSq) ^ 2) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_); ring
      _ = (∫ ω, ((μ[Z | m]) ω - μ[μ[Z | m]]) ^ 2 ∂μ +
            ∫ ω, 2 * (μ[μ[Z | m]] - σSq) * ((μ[Z | m]) ω - μ[μ[Z | m]]) ∂μ) +
            (μ[μ[Z | m]] - σSq) ^ 2 := by
            rw [integral_add h12 (integrable_const _), integral_add h1 h2,
              integral_const, probReal_univ, one_smul]
      _ = Var[μ[Z | m]; μ] + (μ[Z] - σSq) ^ 2 := by
            rw [integral_const_mul, integral_sub (hZc.integrable one_le_two) (integrable_const _),
              integral_const, probReal_univ, one_smul, hvarc, integral_condExp hm]
            simp
  have htot := integral_condVar_add_variance_condExp hm hZ
  linarith

/-! ### 4. Clipping, HOIF density threshold, and joint non-vacuity -/

/-- Interval clipping operator `clip_{[a, b]}(z) = min b (max a z)` from `m.tex:240`. -/
def clipInterval (a b z : ℝ) : ℝ :=
  min b (max a z)

lemma clipInterval_def (a b z : ℝ) : clipInterval a b z = min b (max a z) := by rfl

lemma clipInterval_mem_Icc {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    clipInterval a b z ∈ Set.Icc a b := by
  rw [clipInterval_def]
  exact ⟨le_min hab (le_max_left a z), min_le_left b (max a z)⟩

lemma clipInterval_eq_self {a b v : ℝ} (hv : v ∈ Set.Icc a b) :
    clipInterval a b v = v := by
  rw [clipInterval_def, max_eq_right hv.1, min_eq_right hv.2]

/-- Clipping to `[a, b]` cannot increase distance to any `v ∈ [a, b]` (`m.tex:1660`). -/
lemma abs_clipInterval_sub_le {a b v : ℝ} (hv : v ∈ Set.Icc a b) (z : ℝ) :
    |clipInterval a b z - v| ≤ |z - v| := by
  rw [clipInterval_def]
  rcases le_total z a with hza | haz
  · rw [max_eq_left hza, min_eq_right (hv.1.trans hv.2)]
    rw [abs_of_nonpos (sub_nonpos.mpr hv.1), abs_of_nonpos (sub_nonpos.mpr (hza.trans hv.1))]
    linarith
  · rw [max_eq_right haz]
    rcases le_total b z with hbz | hzb
    · rw [min_eq_left hbz]
      rw [abs_of_nonneg (sub_nonneg.mpr hv.2), abs_of_nonneg (sub_nonneg.mpr (hv.2.trans hbz))]
      linarith
    · rw [min_eq_right hzb]

lemma clipInterval_sub_sq_le {a b v : ℝ} (hv : v ∈ Set.Icc a b) (z : ℝ) :
    (clipInterval a b z - v) ^ 2 ≤ (z - v) ^ 2 := by
  have h := abs_clipInterval_sub_le hv z
  rw [← sq_abs (clipInterval a b z - v), ← sq_abs (z - v)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The Robins et al. (2008) density-regularity threshold `β_g^⋆` from
`eq:robins-density-threshold` (`m.tex:234--238`). -/
noncomputable def betaStar (β_b d : ℝ) : ℝ :=
  β_b * (1 - 4 * β_b / d) / (1 + 2 * β_b / d + 8 * (β_b / d) ^ 2)

lemma betaStar_def (β_b d : ℝ) :
    betaStar β_b d = β_b * (1 - 4 * β_b / d) / (1 + 2 * β_b / d + 8 * (β_b / d) ^ 2) := by
  rfl

lemma betaStar_pos {β_b d : ℝ} (hβ : 0 < β_b) (hd : 4 * β_b < d) : 0 < betaStar β_b d := by
  have hd_pos : 0 < d := by linarith
  have hnum : 0 < β_b * (1 - 4 * β_b / d) := by
    refine mul_pos hβ (sub_pos.mpr ?_)
    exact (div_lt_one hd_pos).mpr hd
  have hden : 0 < 1 + 2 * β_b / d + 8 * (β_b / d) ^ 2 := by positivity
  rw [betaStar_def]
  exact div_pos hnum hden

/-- Second-order orthogonal score `H₁ b₁ b₂ + H₂ b₁ + H₃ b₂ + H₄` from the expected conditional
covariance specialization `A = Y`, `H₁ = 1`, `H₂ = H₃ = -Y`, `H₄ = Y²` (`m.tex:239, 715`). -/
def hoifSecondOrderScore (y b₁ b₂ : ℝ) : ℝ :=
  1 * (b₁ * b₂) + (-y) * b₁ + (-y) * b₂ + y ^ 2

lemma hoifSecondOrderScore_eq_mul (y b₁ b₂ : ℝ) :
    hoifSecondOrderScore y b₁ b₂ = (y - b₁) * (y - b₂) := by
  simp only [hoifSecondOrderScore]
  ring

/-- Algebraic and moment specialization of the Robins et al. (2008) expected conditional
covariance problem (`m.tex:239, 715`): taking `A = Y = f(X) + ε`, both conditional mean
nuisances equal to `f`, and `H₁ = 1`, `H₂ = H₃ = -Y`, `H₄ = Y²` recovers `E[Y | X] = f(X)`,
pointwise score `(Y - f(X))²`, and target `E[Var(Y | X)] = σ²`. -/
theorem hoif_covariance_specialization {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) :
    (∀ᵐ x ∂(designMeasure θ.p),
      ErrorMomentsAt c.M4 θ.sigmaSq θ.Q x →
        (∫ u, (θ.f x + u) ∂(θ.Q x) = θ.f x) ∧
        (∫ u, hoifSecondOrderScore (θ.f x + u) (θ.f x) (θ.f x) ∂(θ.Q x) = θ.sigmaSq)) ∧
    (∫ ω : EuclideanSpace ℝ (Fin c.d) × ℝ,
      hoifSecondOrderScore (θ.f ω.1 + ω.2) (θ.f ω.1) (θ.f ω.1)
        ∂((designMeasure θ.p) ⊗ₘ θ.Q) = θ.sigmaSq) := by
  have hIsProb : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have hQ_mk : ProbabilityTheory.IsMarkovKernel θ.Q := θ.isMarkovKernel_Q
  have hpt : ∀ x, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q x →
      (∫ u, (θ.f x + u) ∂(θ.Q x) = θ.f x) ∧
      (∫ u, hoifSecondOrderScore (θ.f x + u) (θ.f x) (θ.f x) ∂(θ.Q x) = θ.sigmaSq) := by
    intro x hx
    have h1 : Integrable (fun u : ℝ => u) (θ.Q x) := by
      refine (hx.2.2.1.add (integrable_const 1)).mono' measurable_id.aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs]
      rcases le_or_gt |u| 1 with hu | hu
      · have h0 : 0 ≤ (u ^ 4 : ℝ) := by positivity
        dsimp only [Pi.add_apply]
        linarith
      · have hpow : |u| ≤ |u| ^ 4 := by
          have := pow_le_pow_right₀ hu.le (by omega : 1 ≤ 4)
          simpa using this
        have hu4 : |u| ^ 4 = u ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        dsimp only [Pi.add_apply]
        linarith
    constructor
    · rw [integral_add (integrable_const (θ.f x)) h1, integral_const, probReal_univ, one_smul,
        hx.1, add_zero]
    · have hscore : (fun u : ℝ => hoifSecondOrderScore (θ.f x + u) (θ.f x) (θ.f x)) =
          fun u => u ^ 2 := by
        ext u
        rw [hoifSecondOrderScore_eq_mul]
        ring
      rw [hscore, hx.2.1]
  refine ⟨Filter.Eventually.of_forall hpt, ?_⟩
  have hscore_prod : (fun ω : EuclideanSpace ℝ (Fin c.d) × ℝ =>
      hoifSecondOrderScore (θ.f ω.1 + ω.2) (θ.f ω.1) (θ.f ω.1)) =
      fun ω => ω.2 ^ 2 := by
    ext ω
    rw [hoifSecondOrderScore_eq_mul]
    ring
  rw [hscore_prod]
  have hint_prod : Integrable (fun ω : EuclideanSpace ℝ (Fin c.d) × ℝ => ω.2 ^ 2)
      ((designMeasure θ.p) ⊗ₘ θ.Q) := by
    refine (Measure.integrable_compProd_iff (measurable_snd.pow_const 2).aestronglyMeasurable).mpr
      ⟨?_, ?_⟩
    · refine hθ.2.2.2.2.mono fun x hx => ?_
      refine (hx.2.2.1.add (integrable_const 1)).mono'
        (measurable_id.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_sq]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (u ^ 2 - 1), show u ^ 4 = (u ^ 2) ^ 2 from by ring]
    · have hae : (fun x => ∫ u, ‖u ^ 2‖ ∂(θ.Q x)) =ᵐ[designMeasure θ.p]
          fun _ => θ.sigmaSq := by
        refine hθ.2.2.2.2.mono fun x hx => ?_
        dsimp only
        have hnorm : (fun u : ℝ => ‖u ^ 2‖) = fun u : ℝ => u ^ 2 := by
          ext u; rw [Real.norm_of_nonneg (sq_nonneg u)]
        rw [hnorm, hx.2.1]
      exact (integrable_const θ.sigmaSq).congr hae.symm
  rw [Measure.integral_compProd hint_prod]
  have hae_int : (fun x => ∫ u, u ^ 2 ∂(θ.Q x)) =ᵐ[designMeasure θ.p] fun _ => θ.sigmaSq :=
    hθ.2.2.2.2.mono fun x hx => hx.2.1
  rw [integral_congr_ae hae_int, integral_const, probReal_univ, one_smul]

private noncomputable def rademacherMeasure (a : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac (-a)

private lemma isProbabilityMeasure_rademacherMeasure (a : ℝ) :
    IsProbabilityMeasure (rademacherMeasure a) := by
  refine ⟨?_⟩
  rw [rademacherMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ a),
    Measure.dirac_apply_of_mem (Set.mem_univ (-a)), mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma integrable_rademacherMeasure (a : ℝ) (g : ℝ → ℝ) :
    Integrable g (rademacherMeasure a) := by
  have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (-a)) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  exact h1.add_measure h2

private lemma integral_rademacherMeasure (a : ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ u, g u ∂(rademacherMeasure a) = (1 / 2 : ℝ) * g a + (1 / 2 : ℝ) * g (-a) := by
  have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (-a)) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  rw [rademacherMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac' g a hg.stronglyMeasurable, integral_dirac' g (-a) hg.stronglyMeasurable,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]

/-- Joint non-vacuity: every `ModelConstants` tuple `c` admits a parameter `θ` in
`Θ(β_b, β_g, d)` using uniform design, zero regression function, `σ² = vMin`, and symmetric
two-point Rademacher errors `±√vMin` (whose fourth moment `vMin² ≤ vMax² < M4` matches
the sharp requirement `M4 > vMax²` from `m.tex:214`). -/
theorem exists_mem_inTheta (c : ModelConstants) :
    ∃ θ : RegressionParam c.d, InTheta c θ := by
  let μ0 : Measure ℝ := rademacherMeasure (Real.sqrt c.vMin)
  have hμ0_prob : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_rademacherMeasure (Real.sqrt c.vMin)
  let Q0 : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin c.d)) ℝ :=
    ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin c.d)) μ0
  have hQ0_mk : ProbabilityTheory.IsMarkovKernel Q0 := inferInstance
  let θ : RegressionParam c.d :=
    { p := fun _ => (1 : ℝ)
      f := fun _ => (0 : ℝ)
      sigmaSq := c.vMin
      Q := Q0
      isMarkovKernel_Q := hQ0_mk
      measurable_p := measurable_const
      measurable_f := measurable_const }
  refine ⟨θ, ?_, ?_, le_rfl, c.vMin_le_vMax, ?_⟩
  · have hU_ne : c.U.Nonempty := (nonempty_unitCube c.d).mono c.unitCube_subset_U
    refine ⟨fun _ => (1 : ℝ),
      const_mem_holderBall 1 hU_ne (by rw [abs_one]; exact c.one_le_L),
      fun _ _ => rfl, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun _ => ⟨c.pMin_lt_one.le, c.one_lt_pMax.le⟩
    · rw [setIntegral_const, smul_eq_mul, mul_one]
      have hv : (volume.real (unitCube c.d) : ℝ) = 1 := by
        rw [measureReal_def, volume_unitCube c.d, ENNReal.toReal_one]
      exact hv
  · have hU_ne : c.U.Nonempty := (nonempty_unitCube c.d).mono c.unitCube_subset_U
    refine ⟨fun _ => (0 : ℝ),
      const_mem_holderBall 0 hU_ne (by rw [abs_zero]; exact c.zero_lt_L.le),
      fun _ _ => rfl⟩
  · refine Filter.Eventually.of_forall fun x => ?_
    have hQx : Q0 x = μ0 := ProbabilityTheory.Kernel.const_apply μ0 x
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hQx, integral_rademacherMeasure _ (fun u : ℝ => u) measurable_id]
      ring
    · rw [hQx, integral_rademacherMeasure _ (fun u : ℝ => u ^ 2) (measurable_id.pow_const 2)]
      have hsq : Real.sqrt c.vMin ^ 2 = c.vMin := Real.sq_sqrt c.zero_lt_vMin.le
      calc
        1 / 2 * Real.sqrt c.vMin ^ 2 + 1 / 2 * (-Real.sqrt c.vMin) ^ 2
            = Real.sqrt c.vMin ^ 2 := by ring
        _ = c.vMin := hsq
    · rw [hQx]
      exact integrable_rademacherMeasure _ _
    · rw [hQx, integral_rademacherMeasure _ (fun u : ℝ => u ^ 4) (measurable_id.pow_const 4)]
      have hsq : Real.sqrt c.vMin ^ 2 = c.vMin := Real.sq_sqrt c.zero_lt_vMin.le
      have h4 : Real.sqrt c.vMin ^ 4 = c.vMin ^ 2 := by
        calc
          Real.sqrt c.vMin ^ 4 = (Real.sqrt c.vMin ^ 2) ^ 2 := by ring
          _ = c.vMin ^ 2 := by rw [hsq]
      calc
        1 / 2 * Real.sqrt c.vMin ^ 4 + 1 / 2 * (-Real.sqrt c.vMin) ^ 4
            = Real.sqrt c.vMin ^ 4 := by ring
        _ = c.vMin ^ 2 := h4
        _ ≤ c.vMax ^ 2 := pow_le_pow_left₀ c.zero_lt_vMin.le c.vMin_le_vMax 2
        _ ≤ c.M4 := c.vMax_sq_lt_M4.le

/-- Unconditional non-degenerate joint-hypothesis witness in the low-regularity regime
`β_g ≤ β_g^⋆(β_b, d)` with `d = 5 > 4`, `4 β_b = 9/2 < 5`, `vMin = 1 < 2 = vMax`, and
non-empty parameter class `Θ(β_b, β_g, d)`. -/
theorem exists_modelConstants_lowReg :
    ∃ c : ModelConstants, 4 < c.d ∧ 4 * c.β_b < c.d ∧ c.vMin < c.vMax ∧
      c.β_g ≤ betaStar c.β_b c.d ∧ ∃ θ : RegressionParam c.d, InTheta c θ := by
  let c : ModelConstants :=
    { d := 5
      U := Set.univ
      β_b := 9 / 8
      β_g := 1 / 20
      L := 1
      pMin := 1 / 2
      pMax := 2
      vMin := 1
      vMax := 2
      M4 := 5
      isOpen_U := isOpen_univ
      unitCube_subset_U := Set.subset_univ _
      one_lt_βb := by norm_num
      zero_lt_βg := by norm_num
      one_le_L := le_rfl
      zero_lt_pMin := by norm_num
      pMin_lt_one := by norm_num
      one_lt_pMax := by norm_num
      zero_lt_vMin := by norm_num
      vMin_le_vMax := by norm_num
      vMax_sq_lt_M4 := by norm_num }
  refine ⟨c, by decide, by dsimp [c]; norm_num, by dsimp [c]; norm_num, ?_, exists_mem_inTheta c⟩
  dsimp [c]
  rw [betaStar_def]
  norm_num

/-- Unconditional non-degenerate joint-hypothesis witness in the high-regularity regime
`β_g > β_g^⋆(β_b, d)` with `d = 5 > 4`, `4 β_b = 9/2 < 5`, `vMin = 1 < 2 = vMax`, and
non-empty parameter class `Θ(β_b, β_g, d)`. -/
theorem exists_modelConstants_highReg :
    ∃ c : ModelConstants, 4 < c.d ∧ 4 * c.β_b < c.d ∧ c.vMin < c.vMax ∧
      betaStar c.β_b c.d < c.β_g ∧ ∃ θ : RegressionParam c.d, InTheta c θ := by
  let c : ModelConstants :=
    { d := 5
      U := Set.univ
      β_b := 9 / 8
      β_g := 1
      L := 1
      pMin := 1 / 2
      pMax := 2
      vMin := 1
      vMax := 2
      M4 := 5
      isOpen_U := isOpen_univ
      unitCube_subset_U := Set.subset_univ _
      one_lt_βb := by norm_num
      zero_lt_βg := by norm_num
      one_le_L := le_rfl
      zero_lt_pMin := by norm_num
      pMin_lt_one := by norm_num
      one_lt_pMax := by norm_num
      zero_lt_vMin := by norm_num
      vMin_le_vMax := by norm_num
      vMax_sq_lt_M4 := by norm_num }
  refine ⟨c, by decide, by dsimp [c]; norm_num, by dsimp [c]; norm_num, ?_, exists_mem_inTheta c⟩
  dsimp [c]
  rw [betaStar_def]
  norm_num

end Papers.arxiv_2609_08783


