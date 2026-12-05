module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
public import Papers.arxiv_2601_01447.Model
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Stochastic Annuity Capital Reserve Model and Itô SDEs

Formalization of the filtered stochastic capital reserve process and continuous Brownian Itô SDE
realizations for Platon Promyslov's *"On the integro-differential equation arising in the ruin
problem for annuity payment models"* (`arXiv:2601.01447`):
1. `ReserveModel`, `IsValidReserveModel`: filtered probability space carrying a standard Brownian
   motion $W$ and an independent Poisson random measure $p(dt, dy)$ with intensity
   $\lambda\,dt \otimes \nu(dy)$.
2. `discountBase`, `reserveHat`, `compoundPoissonJump`, `businessProcess`, `reserveProcess`, and
   continuous `IsItoProcess` SDE realizations before and between jumps.

## Main declarations

* `Papers.«arxiv-2601.01447».ReserveModel`, `Papers.«arxiv-2601.01447».IsValidReserveModel`,
  `Papers.«arxiv-2601.01447».discountBase`, `Papers.«arxiv-2601.01447».reserveHat`,
  `Papers.«arxiv-2601.01447».compoundPoissonJump`, `Papers.«arxiv-2601.01447».businessProcess`,
  `Papers.«arxiv-2601.01447».reserveProcess`, `Papers.«arxiv-2601.01447».discountBase_isItoProcess`,
  `Papers.«arxiv-2601.01447».reserveHat_isItoProcess`,
  `Papers.«arxiv-2601.01447».reserveProcess_eq_itoIntegral_before_first_jump`,
  `Papers.«arxiv-2601.01447».reserveProcess_sub_eq_of_no_jump`.

## Source correspondence

* Section 1 (\ref{one})–(\ref{two}): `ReserveModel`, `IsValidReserveModel`, `discountBase`,
  `reserveHat`, `compoundPoissonJump`, `businessProcess`, `reserveProcess`,
  `discountBase_isItoProcess`, `reserveHat_isItoProcess`,
  `reserveProcess_eq_itoIntegral_before_first_jump`, `reserveProcess_sub_eq_of_no_jump`.

## Formalization notes

* In Section 3 (line 343), the informal display for $dZ_t$ omits the factor $\kappa$ in the
  diffusion coefficient; the true stochastic exponential matching (\ref{two}) uses
  $p.\mathrm{vol} = \kappa\sigma$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447
/-! ### 1. Filtered Stochastic Reserve Model Carrier -/

/-- Filtered probability space carrying the driving standard Brownian motion `W` and the
Poisson random measure `jumpMeasure` of positive annuity jump arrivals. -/
@[ext]
structure ReserveModel (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  /-- Probability measure on the sample space `Ω`. -/
  P : Measure Ω
  /-- Filtration with respect to which `W` is a Brownian motion and `jumpMeasure` is adapted. -/
  ℱ : Filtration ℝ≥0 mΩ
  /-- Driving standard Brownian motion. -/
  W : ℝ≥0 → Ω → ℝ
  /-- Marked Poisson random measure of jump arrival times and jump sizes. -/
  jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)

/-- Validity predicate asserting that `m` realizes the annuity reserve model with parameters `p`
and jump-size distribution `ν`. -/
def IsValidReserveModel {Ω : Type*} [MeasurableSpace Ω] (p : AnnuityParams) (ν : Measure ℝ)
    (m : ReserveModel Ω) : Prop :=
  IsProbabilityMeasure m.P ∧ IsFilteredPreBrownianReal m.ℱ m.W m.P ∧
    (∀ ω, Continuous (fun t ↦ m.W t ω)) ∧ (∀ ω, m.W 0 ω = 0) ∧
    IsPoissonRandomMeasure m.P m.jumpMeasure ((ENNReal.ofReal p.lam • nnvolume).prod ν) ∧
    (∀ t : ℝ≥0,
      Measurable[m.ℱ t] (fun ω ↦ (m.jumpMeasure ω).restrict (Iic t ×ˢ (univ : Set ℝ)))) ∧
    IndepFun m.jumpMeasure (fun ω t ↦ m.W t ω) m.P ∧
    (∀ s : ℝ≥0, Indep
      (.comap (fun ω ↦ (m.jumpMeasure ω).restrict (Ioi s ×ˢ (univ : Set ℝ)))
        (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ))))
      (m.ℱ s) m.P)

theorem isValidReserveModel_def {Ω : Type*} [MeasurableSpace Ω] (p : AnnuityParams) (ν : Measure ℝ)
    (m : ReserveModel Ω) :
    IsValidReserveModel p ν m ↔
      IsProbabilityMeasure m.P ∧ IsFilteredPreBrownianReal m.ℱ m.W m.P ∧
        (∀ ω, Continuous (fun t ↦ m.W t ω)) ∧ (∀ ω, m.W 0 ω = 0) ∧
        IsPoissonRandomMeasure m.P m.jumpMeasure ((ENNReal.ofReal p.lam • nnvolume).prod ν) ∧
        (∀ t : ℝ≥0,
          Measurable[m.ℱ t] (fun ω ↦ (m.jumpMeasure ω).restrict (Iic t ×ˢ (univ : Set ℝ)))) ∧
        IndepFun m.jumpMeasure (fun ω t ↦ m.W t ω) m.P ∧
        (∀ s : ℝ≥0, Indep
          (.comap (fun ω ↦ (m.jumpMeasure ω).restrict (Ioi s ×ˢ (univ : Set ℝ)))
            (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ))))
          (m.ℱ s) m.P) := Iff.rfl

@[simp, grind =]
theorem isValidReserveModel_iff {Ω : Type*} [MeasurableSpace Ω] (p : AnnuityParams) (ν : Measure ℝ)
    (m : ReserveModel Ω) :
    IsValidReserveModel p ν m ↔
      IsProbabilityMeasure m.P ∧ IsFilteredPreBrownianReal m.ℱ m.W m.P ∧
        (∀ ω, Continuous (fun t ↦ m.W t ω)) ∧ (∀ ω, m.W 0 ω = 0) ∧
        IsPoissonRandomMeasure m.P m.jumpMeasure ((ENNReal.ofReal p.lam • nnvolume).prod ν) ∧
        (∀ t : ℝ≥0,
          Measurable[m.ℱ t] (fun ω ↦ (m.jumpMeasure ω).restrict (Iic t ×ˢ (univ : Set ℝ)))) ∧
        IndepFun m.jumpMeasure (fun ω t ↦ m.W t ω) m.P ∧
        (∀ s : ℝ≥0, Indep
          (.comap (fun ω ↦ (m.jumpMeasure ω).restrict (Ioi s ×ˢ (univ : Set ℝ)))
            (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ))))
          (m.ℱ s) m.P) := Iff.rfl

namespace IsValidReserveModel
variable {Ω : Type*} [MeasurableSpace Ω] {p : AnnuityParams} {ν : Measure ℝ}
  {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m)
include hm
theorem isProbabilityMeasure : IsProbabilityMeasure m.P := hm.1
theorem isFilteredPreBrownian : IsFilteredPreBrownianReal m.ℱ m.W m.P := hm.2.1
theorem continuous_W (ω : Ω) : Continuous (fun t ↦ m.W t ω) := hm.2.2.1 ω
theorem eval_zero_W (ω : Ω) : m.W 0 ω = 0 := hm.2.2.2.1 ω
theorem isPoissonRandomMeasure :
    IsPoissonRandomMeasure m.P m.jumpMeasure ((ENNReal.ofReal p.lam • nnvolume).prod ν) :=
  hm.2.2.2.2.1
theorem adapted_jumpMeasure (t : ℝ≥0) :
    Measurable[m.ℱ t] (fun ω ↦ (m.jumpMeasure ω).restrict (Iic t ×ˢ (univ : Set ℝ))) :=
  hm.2.2.2.2.2.1 t
theorem indepFun_jumpMeasure_W : IndepFun m.jumpMeasure (fun ω t ↦ m.W t ω) m.P :=
  hm.2.2.2.2.2.2.1
theorem indep_postJump_filtration (s : ℝ≥0) :
    Indep (.comap (fun ω ↦ (m.jumpMeasure ω).restrict (Ioi s ×ˢ (univ : Set ℝ)))
      (inferInstance : MeasurableSpace (Measure (ℝ≥0 × ℝ)))) (m.ℱ s) m.P :=
  hm.2.2.2.2.2.2.2 s
end IsValidReserveModel

/-! ### 2. Capital Reserve Processes and Itô SDE -/

section Processes
variable {Ω : Type*}

/-- Homogeneous geometric Brownian motion factor
$Z_t = \exp(((a-r)\kappa + r - \frac{1}{2}\kappa^2\sigma^2) t + \kappa\sigma W_t)$. -/
def discountBase (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  geometricBrownianMotion 1 p.drift p.vol W t ω

theorem discountBase_def (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) :
    discountBase p W = geometricBrownianMotion 1 p.drift p.vol W := rfl

@[simp, grind =]
theorem discountBase_apply (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    discountBase p W t ω = Real.exp ((p.drift - p.vol ^ 2 / 2) * (t : ℝ) + p.vol * W t ω) := by
  simp [discountBase, geometricBrownianMotion_def]

theorem discountBase_pos (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < discountBase p W t ω := geometricBrownianMotion_pos zero_lt_one _ _ W t ω

theorem discountBase_nonneg (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ discountBase p W t ω := (discountBase_pos p W t ω).le

theorem discountBase_ne_zero (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    discountBase p W t ω ≠ 0 := (discountBase_pos p W t ω).ne'

theorem discountBase_zero (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : W 0 ω = 0) :
    discountBase p W 0 ω = 1 := by simp [h0]

theorem continuous_discountBase (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω)) : Continuous (fun t ↦ discountBase p W t ω) := by
  simp only [discountBase_apply]; fun_prop

theorem adapted_discountBase [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) : Adapted ℱ (discountBase p W) :=
  fun t ↦ by
    have hfun : discountBase p W t =
        fun ω ↦ Real.exp ((p.drift - p.vol ^ 2 / 2) * (t : ℝ) + p.vol * W t ω) := by
      ext ω; exact discountBase_apply p W t ω
    rw [hfun]
    exact Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul (hW t)))

theorem stronglyAdapted_discountBase [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) :
    StronglyAdapted ℱ (discountBase p W) :=
  fun t ↦ (adapted_discountBase p hW t).stronglyMeasurable

theorem isStronglyPredictable_discountBase [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsStronglyPredictable ℱ (discountBase p W) :=
  (stronglyAdapted_discountBase p hW).isStronglyPredictable_of_continuous
    fun ω ↦ continuous_discountBase p (hc ω)

theorem isStronglyPredictable_inv_discountBase [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsStronglyPredictable ℱ (fun t ω ↦ (discountBase p W t ω)⁻¹) :=
  StronglyAdapted.isStronglyPredictable_of_continuous
    (fun t ↦ ((adapted_discountBase p hW t).inv).stronglyMeasurable)
    fun ω ↦ (continuous_discountBase p (hc ω)).inv₀ (discountBase_ne_zero p W · ω)

/-- Jump-free capital reserve process $\hat{X}^u_t = Z_t(u - c \int_0^t Z_s^{-1}\,ds)$. -/
def reserveHat (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (u : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  discountBase p W t ω * (u - p.c * ∫ s in Ioc 0 t, (discountBase p W s ω)⁻¹ ∂nnvolume)

theorem reserveHat_def (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (u : ℝ) :
    reserveHat p W u = fun t ω ↦
      discountBase p W t ω * (u - p.c * ∫ s in Ioc 0 t, (discountBase p W s ω)⁻¹ ∂nnvolume) := rfl

@[simp, grind =]
theorem reserveHat_apply (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) (u : ℝ) (t : ℝ≥0) (ω : Ω) :
    reserveHat p W u t ω =
      discountBase p W t ω * (u - p.c * ∫ s in Ioc 0 t, (discountBase p W s ω)⁻¹ ∂nnvolume) := rfl

theorem reserveHat_zero (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} (u : ℝ) {ω : Ω} (h0 : W 0 ω = 0) :
    reserveHat p W u 0 ω = u := by rw [reserveHat_apply, discountBase_zero p h0]; simp

theorem integrableOn_inv_discountBase (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω)) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ (discountBase p W s ω)⁻¹) (Ioc 0 T) nnvolume :=
  (((continuous_discountBase p hW).inv₀
    (discountBase_ne_zero p W · ω)).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem continuous_reserveHat (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} (u : ℝ) {ω : Ω}
    (hW : Continuous (fun t ↦ W t ω)) : Continuous (fun t ↦ reserveHat p W u t ω) := by
  simp only [reserveHat_apply]
  exact (continuous_discountBase p hW).mul (continuous_const.sub (continuous_const.mul
    (continuous_integral_Ioc_of_forall_integrable (integrableOn_inv_discountBase p hW))))

theorem isStronglyPredictable_reserveHat [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (u : ℝ) :
    IsStronglyPredictable ℱ (reserveHat p W u) :=
  (isStronglyPredictable_discountBase p hW hc).mul (stronglyMeasurable_const.sub
    ((isStronglyPredictable_integral_Ioc
      (isStronglyPredictable_inv_discountBase p hW hc)).const_mul p.c))

theorem stronglyAdapted_reserveHat [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (u : ℝ) :
    StronglyAdapted ℱ (reserveHat p W u) :=
  (isStronglyPredictable_reserveHat p hW hc u).stronglyAdapted

theorem adapted_reserveHat [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ}
    (hW : Adapted ℱ W) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (u : ℝ) :
    Adapted ℱ (reserveHat p W u) := (stronglyAdapted_reserveHat p hW hc u).adapted

theorem reserveHat_mono_initial (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ) {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) (t : ℝ≥0) (ω : Ω) : reserveHat p W u₁ t ω ≤ reserveHat p W u₂ t ω := by
  simp only [reserveHat_apply]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hu _) (discountBase_nonneg p W t ω)

/-- Compound Poisson jump sum $\sum_{0 < T_i \le t} \xi_i$. -/
def compoundPoissonJump (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ q in (Ioc 0 t ×ˢ (univ : Set ℝ)), q.2 ∂(jumpMeasure ω)

theorem compoundPoissonJump_def (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) :
    compoundPoissonJump jumpMeasure = fun t ω ↦
      ∫ q in (Ioc 0 t ×ˢ (univ : Set ℝ)), q.2 ∂(jumpMeasure ω) := rfl

@[simp, grind =]
theorem compoundPoissonJump_apply (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (t : ℝ≥0) (ω : Ω) :
    compoundPoissonJump jumpMeasure t ω =
      ∫ q in (Ioc 0 t ×ˢ (univ : Set ℝ)), q.2 ∂(jumpMeasure ω) := rfl

theorem compoundPoissonJump_zero (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (ω : Ω) :
    compoundPoissonJump jumpMeasure 0 ω = 0 := by simp [compoundPoissonJump_apply]

/-- Cramér–Lundberg business process $P_t = -c t + \sum_{0 < T_i \le t} \xi_i$. -/
def businessProcess (p : AnnuityParams) (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ))
    (t : ℝ≥0) (ω : Ω) : ℝ := -p.c * t + compoundPoissonJump jumpMeasure t ω

theorem businessProcess_def (p : AnnuityParams) (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) :
    businessProcess p jumpMeasure = fun t ω ↦ -p.c * t + compoundPoissonJump jumpMeasure t ω :=
  rfl

@[simp, grind =]
theorem businessProcess_apply (p : AnnuityParams) (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ))
    (t : ℝ≥0) (ω : Ω) :
    businessProcess p jumpMeasure t ω = -p.c * t + compoundPoissonJump jumpMeasure t ω := rfl

theorem businessProcess_zero (p : AnnuityParams) (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (ω : Ω) :
    businessProcess p jumpMeasure 0 ω = 0 := by simp [businessProcess_apply]

/-- Capital reserve process $X^u_t = Z_t\big(u + \int_0^t Z_s^{-1}\,dP_s\big)$. -/
def reserveProcess (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  discountBase p W t ω *
    (u - p.c * ∫ s in Ioc 0 t, (discountBase p W s ω)⁻¹ ∂nnvolume +
      ∫ q in (Ioc 0 t ×ˢ (univ : Set ℝ)), (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpMeasure ω))

theorem reserveProcess_def (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) :
    reserveProcess p W jumpMeasure u = fun t ω ↦
      discountBase p W t ω *
        (u - p.c * ∫ s in Ioc 0 t, (discountBase p W s ω)⁻¹ ∂nnvolume +
          ∫ q in (Ioc 0 t ×ˢ (univ : Set ℝ)),
            (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpMeasure ω)) := rfl

@[simp, grind =]
theorem reserveProcess_apply (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) (t : ℝ≥0) (ω : Ω) :
    reserveProcess p W jumpMeasure u t ω =
      discountBase p W t ω *
        (u - p.c * ∫ s in Ioc 0 t, (discountBase p W s ω)⁻¹ ∂nnvolume +
          ∫ q in (Ioc 0 t ×ˢ (univ : Set ℝ)),
            (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpMeasure ω)) := rfl

theorem reserveProcess_zero (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) {ω : Ω} (h0 : W 0 ω = 0) :
    reserveProcess p W jumpMeasure u 0 ω = u := by
  rw [reserveProcess_apply, discountBase_zero p h0]; simp

theorem reserveProcess_eq_reserveHat_add (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) (t : ℝ≥0) (ω : Ω) :
    reserveProcess p W jumpMeasure u t ω =
      reserveHat p W u t ω +
        discountBase p W t ω *
          ∫ q in (Ioc 0 t ×ˢ (univ : Set ℝ)),
            (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpMeasure ω) := by
  simp only [reserveProcess_apply, reserveHat_apply]; ring

theorem reserveProcess_eq_reserveHat_of_no_jump_zero (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) {t : ℝ≥0} {ω : Ω}
    (hno : jumpMeasure ω (Ioc 0 t ×ˢ (univ : Set ℝ)) = 0) :
    reserveProcess p W jumpMeasure u t ω = reserveHat p W u t ω := by
  rw [reserveProcess_eq_reserveHat_add, Measure.restrict_eq_zero.mpr hno, integral_zero_measure,
    mul_zero, add_zero]

theorem jumpIntegral_eq_of_no_jump (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω)
    (hno : jumpMeasure ω (Ioc s t ×ˢ (univ : Set ℝ)) = 0) :
    (∫ q in (Ioc 0 t ×ˢ (univ : Set ℝ)), (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpMeasure ω)) =
      (∫ q in (Ioc 0 s ×ˢ (univ : Set ℝ)), (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpMeasure ω)) := by
  have hunion : Ioc (0 : ℝ≥0) t ×ˢ (univ : Set ℝ) =
      (Ioc (0 : ℝ≥0) s ×ˢ (univ : Set ℝ)) ∪ (Ioc s t ×ˢ (univ : Set ℝ)) := by
    rw [← union_prod, @Ioc_union_Ioc_eq_Ioc ℝ≥0 _ 0 s t (zero_le : (0 : ℝ≥0) ≤ s) hst]
  have h1 : (jumpMeasure ω).restrict (Ioc (0 : ℝ≥0) t ×ˢ (univ : Set ℝ)) =
      (jumpMeasure ω).restrict (Ioc 0 s ×ˢ (univ : Set ℝ)) +
        (jumpMeasure ω).restrict (Ioc s t ×ˢ (univ : Set ℝ)) := by
    rw [hunion]
    exact Measure.restrict_union (Set.disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl)))
      (measurableSet_Ioc.prod MeasurableSet.univ)
  rw [Measure.restrict_eq_zero.mpr hno, add_zero] at h1
  exact congrArg (∫ q, (discountBase p W q.1 ω)⁻¹ * q.2 ∂·) h1

theorem integral_Ioc_split_nnreal {g : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hint : IntegrableOn g (Ioc 0 t) nnvolume) :
    (∫ r in Ioc 0 t, g r ∂nnvolume) =
      (∫ r in Ioc 0 s, g r ∂nnvolume) + (∫ r in Ioc s t, g r ∂nnvolume) := by
  have hres : (∫ r in Ioc (0 : ℝ≥0) t, g r ∂nnvolume) =
      (∫ r in Ioc 0 s ∪ Ioc s t, g r ∂nnvolume) :=
    congrArg (∫ r, g r ∂·)
      (congrArg nnvolume.restrict (@Ioc_union_Ioc_eq_Ioc ℝ≥0 _ 0 s t zero_le hst).symm)
  rw [hres]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint.mono_set (Ioc_subset_Ioc_right hst)) (hint.mono_set (Ioc_subset_Ioc_left zero_le))

theorem reserveProcess_eq_of_no_jump (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ}
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) {s t : ℝ≥0} (hst : s ≤ t) {ω : Ω}
    (hW : Continuous (fun r ↦ W r ω)) (hno : jumpMeasure ω (Ioc s t ×ˢ (univ : Set ℝ)) = 0) :
    reserveProcess p W jumpMeasure u t ω =
      (discountBase p W t ω / discountBase p W s ω) * reserveProcess p W jumpMeasure u s ω -
        p.c * discountBase p W t ω * ∫ r in Ioc s t, (discountBase p W r ω)⁻¹ ∂nnvolume := by
  have hZs : discountBase p W s ω ≠ 0 := discountBase_ne_zero p W s ω
  simp only [reserveProcess_apply]
  rw [jumpIntegral_eq_of_no_jump p W jumpMeasure hst ω hno,
    integral_Ioc_split_nnreal hst (integrableOn_inv_discountBase p hW t)]
  field_simp; ring

theorem reserveProcess_mono_initial (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (t : ℝ≥0) (ω : Ω) :
    reserveProcess p W jumpMeasure u₁ t ω ≤ reserveProcess p W jumpMeasure u₂ t ω := by
  simp only [reserveProcess_apply]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (sub_le_sub_right hu _) _)
    (discountBase_nonneg p W t ω)

/-! #### Itô Process Realizations and Local SDE -/

section ItoSDE
variable [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma isItoProcess_const_mul {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hd1 : deriv (fun x : ℝ ↦ c * x) = fun _ ↦ c := by ext x; simp
  have hd2 : deriv (deriv (fun x : ℝ ↦ c * x)) = fun _ ↦ (0 : ℝ) := by rw [hd1]; ext x; simp
  simpa [hd1, hd2] using hX.comp_contDiff (contDiff_const.mul contDiff_id)

private lemma isItoProcess_sub {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (X₁ - X₂) (μ₁ - μ₂) (σ₁ - σ₂) := by
  have hneg : IsItoProcess ℱ W P (-X₂) (-μ₂) (-σ₂) := by
    simpa [Pi.neg_def] using isItoProcess_const_mul h₂ (-1)
  simpa [sub_eq_add_neg] using h₁.add hneg

private lemma isItoProcess_mul {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω * X₂ t ω)
      (fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω)
      (fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω) := by
  have hsq : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by ext x; simp [mul_comm]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by rw [hd1]; ext x; simp
  have hdiff := isItoProcess_const_mul
    (isItoProcess_sub ((h₁.add h₂).comp_contDiff hsq) ((isItoProcess_sub h₁ h₂).comp_contDiff hsq))
    (1 / 4 : ℝ)
  rw [hd2, hd1] at hdiff
  convert hdiff using 1 <;> ext t ω <;> simp only [Pi.add_apply, Pi.sub_apply] <;> ring

private lemma isItoProcess_integral_Ioc (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ : ℝ≥0 → Ω → ℝ}
    (hμ_pred : IsStronglyPredictable ℱ μ)
    (hμ_int : ∀ ω, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume) :
    IsItoProcess ℱ W P (fun t ω ↦ ∫ s in Ioc 0 t, μ s ω ∂nnvolume) μ 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW, hc, isStronglyPredictable_integral_Ioc hμ_pred,
    .of_forall fun ω ↦ continuous_integral_Ioc_of_forall_integrable (hμ_int ω),
    hμ_pred, .of_forall hμ_int,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t; simp [h0 t]

private lemma itoProcess_sub_eq {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, X t ω - X s ω = (∫ r in Ioc s t, μ r ω ∂nnvolume) +
      (hX.isFilteredPreBrownian.localItoIntegral σ t ω -
       hX.isFilteredPreBrownian.localItoIntegral σ s ω) := by
  filter_upwards [hX.eq_indist, hX.ae_integrableOn_drift] with ω heq hint
  have ht := heq t; have hs := heq s; have hsp := integral_Ioc_split_nnreal hst (hint t); linarith

/-- `discountBase p m.W` is a continuous Itô process with drift `p.drift * Z_t` and diffusion
`p.vol * Z_t`. -/
theorem discountBase_isItoProcess {p : AnnuityParams} {ν : Measure ℝ} {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) :
    IsItoProcess m.ℱ m.W m.P (discountBase p m.W)
      (fun t ω ↦ p.drift * discountBase p m.W t ω)
      (fun t ω ↦ p.vol * discountBase p m.W t ω) := by
  have := hm.isProbabilityMeasure
  have hc : ∀ᵐ ω ∂m.P, Continuous (fun t ↦ m.W t ω) := .of_forall hm.continuous_W
  have hW_pred : IsStronglyPredictable m.ℱ m.W :=
    hm.isFilteredPreBrownian.adapted.stronglyAdapted.isStronglyPredictable_of_continuous
      hm.continuous_W
  let a : ℝ := p.drift - p.vol ^ 2 / 2
  have ha_pred : IsStronglyPredictable m.ℱ (fun _ _ ↦ a) :=
    ((locallyBrownianIntegrable_const_iff
      (P := m.P)).mpr stronglyMeasurable_const).isStronglyPredictable
  have hA := isItoProcess_integral_Ioc hm.isFilteredPreBrownian hc ha_pred
    fun _ T ↦ integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hB := isItoProcess_const_mul
    (IsItoProcess.of_brownian hm.isFilteredPreBrownian hc hW_pred) p.vol
  have hY := (hA.add hB).comp_contDiff (Real.contDiff_exp.of_le le_top)
  have hd1 : deriv Real.exp = Real.exp := Real.deriv_exp
  have hd2 : deriv (deriv Real.exp) = Real.exp := by rw [hd1, Real.deriv_exp]
  rw [hd2, hd1] at hY
  have hexp : ∀ t ω, Real.exp ((∫ _ in Ioc 0 t, a ∂nnvolume) + p.vol * m.W t ω) =
      discountBase p m.W t ω := fun t ω ↦ by
    simp [discountBase_apply, a, Measure.real_def, nnvolume_Ioc, mul_comm]
  convert hY using 1
  · ext t ω; simp only [Pi.add_apply, hexp]
  · ext t ω; simp only [Pi.add_apply, Pi.zero_apply, Pi.one_apply, zero_add, hexp, a]; ring
  · ext t ω; simp only [Pi.add_apply, Pi.zero_apply, Pi.one_apply, zero_add, hexp]; ring

/-- `reserveHat p m.W u` is a continuous Itô process solving the jump-free SDE. -/
theorem reserveHat_isItoProcess {p : AnnuityParams} {ν : Measure ℝ} {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (u : ℝ) :
    IsItoProcess m.ℱ m.W m.P (reserveHat p m.W u)
      (fun t ω ↦ p.drift * reserveHat p m.W u t ω - p.c)
      (fun t ω ↦ p.vol * reserveHat p m.W u t ω) := by
  have := hm.isProbabilityMeasure
  have hc : ∀ᵐ ω ∂m.P, Continuous (fun t ↦ m.W t ω) := .of_forall hm.continuous_W
  have hZ := discountBase_isItoProcess hm
  have hJ := isItoProcess_integral_Ioc hm.isFilteredPreBrownian hc
    (isStronglyPredictable_inv_discountBase p hm.isFilteredPreBrownian.adapted hm.continuous_W)
    fun ω T ↦ integrableOn_inv_discountBase p (hm.continuous_W ω) T
  have hI := (IsItoProcess.const hm.isFilteredPreBrownian hc
    (stronglyMeasurable_const : StronglyMeasurable[m.ℱ 0] (fun _ : Ω ↦ u))).add
    (isItoProcess_const_mul hJ (-p.c))
  convert isItoProcess_mul hZ hI using 1
  · ext t ω; simp [reserveHat_apply, sub_eq_add_neg]
  · ext t ω; have hZne := discountBase_ne_zero p m.W t ω
    simp only [reserveHat_apply, Pi.add_apply, Pi.zero_apply]; field_simp; ring
  · ext t ω; simp only [reserveHat_apply, Pi.add_apply, Pi.zero_apply]; ring

/-- Before the first jump, `reserveProcess` coincides with `reserveHat` and satisfies the
continuous SDE. -/
theorem reserveProcess_eq_itoIntegral_before_first_jump {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) (u : ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂m.P, m.jumpMeasure ω (Ioc 0 t ×ˢ (univ : Set ℝ)) = 0 →
      reserveProcess p m.W m.jumpMeasure u t ω =
        u + (∫ s in Ioc 0 t, (p.drift * reserveProcess p m.W m.jumpMeasure u s ω - p.c) ∂nnvolume) +
          hm.isFilteredPreBrownian.localItoIntegral
            (fun s ω' ↦ p.vol * reserveHat p m.W u s ω') t ω := by
  filter_upwards [(reserveHat_isItoProcess hm u).eq_indist] with ω hω hno
  rw [reserveProcess_eq_reserveHat_of_no_jump_zero p m.W m.jumpMeasure u hno, hω t,
    reserveHat_zero p u (hm.eval_zero_W ω)]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [reserveProcess_eq_reserveHat_of_no_jump_zero p m.W m.jumpMeasure u
      (measure_mono_null (prod_mono (Ioc_subset_Ioc_right hs.2) Subset.rfl) hno)]

/-- Between jump-free times `s ≤ t`, the increment of `reserveProcess` satisfies the continuous SDE
increment identity on `{ω | m.jumpMeasure ω (Ioc s t ×ˢ univ) = 0}`. -/
theorem reserveProcess_sub_eq_of_no_jump {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) (u : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂m.P, m.jumpMeasure ω (Ioc s t ×ˢ (univ : Set ℝ)) = 0 →
      reserveProcess p m.W m.jumpMeasure u t ω - reserveProcess p m.W m.jumpMeasure u s ω =
        (∫ r in Ioc s t, (p.drift * reserveProcess p m.W m.jumpMeasure u r ω - p.c) ∂nnvolume) +
          (hm.isFilteredPreBrownian.localItoIntegral
            (fun r ω' ↦ p.vol * reserveHat p m.W u r ω') t ω -
           hm.isFilteredPreBrownian.localItoIntegral
            (fun r ω' ↦ p.vol * reserveHat p m.W u r ω') s ω) +
          (∫ q in (Ioc 0 s ×ˢ (univ : Set ℝ)),
            (discountBase p m.W q.1 ω)⁻¹ * q.2 ∂(m.jumpMeasure ω)) *
            (hm.isFilteredPreBrownian.localItoIntegral
              (fun r ω' ↦ p.vol * discountBase p m.W r ω') t ω -
             hm.isFilteredPreBrownian.localItoIntegral
              (fun r ω' ↦ p.vol * discountBase p m.W r ω') s ω) := by
  have hZ := discountBase_isItoProcess hm; have hH := reserveHat_isItoProcess hm u
  filter_upwards [itoProcess_sub_eq hZ hst, itoProcess_sub_eq hH hst,
    hZ.ae_integrableOn_drift, hH.ae_integrableOn_drift] with ω hZ_sub hH_sub hZint hHint hno
  let Js : ℝ := ∫ q in (Ioc 0 s ×ˢ (univ : Set ℝ)),
    (discountBase p m.W q.1 ω)⁻¹ * q.2 ∂(m.jumpMeasure ω)
  have hr_eq : ∀ r ∈ Ioc s t, reserveProcess p m.W m.jumpMeasure u r ω =
      reserveHat p m.W u r ω + discountBase p m.W r ω * Js := fun r hr ↦ by
    rw [reserveProcess_eq_reserveHat_add]; congr 2
    exact jumpIntegral_eq_of_no_jump p m.W m.jumpMeasure hr.1.le ω
      (measure_mono_null (prod_mono (Ioc_subset_Ioc_right hr.2) Subset.rfl) hno)
  have hXt : reserveProcess p m.W m.jumpMeasure u t ω =
      reserveHat p m.W u t ω + discountBase p m.W t ω * Js := by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rw [reserveProcess_eq_reserveHat_add]
    · exact hr_eq t ⟨hlt, le_rfl⟩
  have hint_sum : (∫ r in Ioc s t, (p.drift * reserveProcess p m.W m.jumpMeasure u r ω - p.c)
      ∂nnvolume) = (∫ r in Ioc s t, (p.drift * reserveHat p m.W u r ω - p.c) ∂nnvolume) +
        Js * (∫ r in Ioc s t, p.drift * discountBase p m.W r ω ∂nnvolume) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ by rw [hr_eq r hr]),
      show (fun r ↦ p.drift * (reserveHat p m.W u r ω + discountBase p m.W r ω * Js) - p.c) =
        fun r ↦ (p.drift * reserveHat p m.W u r ω - p.c) +
          (p.drift * discountBase p m.W r ω) * Js from funext fun r ↦ by ring,
      integral_add ((hHint t).mono_set (Ioc_subset_Ioc_left zero_le))
        (((hZint t).mono_set (Ioc_subset_Ioc_left zero_le)).mul_const Js),
      integral_mul_const, mul_comm Js]
  rw [hXt, reserveProcess_eq_reserveHat_add p m.W m.jumpMeasure u s ω,
    show (reserveHat p m.W u t ω + discountBase p m.W t ω * Js) -
      (reserveHat p m.W u s ω + discountBase p m.W s ω * Js) =
      (reserveHat p m.W u t ω - reserveHat p m.W u s ω) +
        Js * (discountBase p m.W t ω - discountBase p m.W s ω) by ring,
    hH_sub, hZ_sub, hint_sum]
  ring

end ItoSDE
end Processes


end Papers.arxiv_2601_01447

end

end
