module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606, https://arxiv.org/abs/2608.05606. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05606.CoupledOperators

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Local Picard Contraction for the Coupled Eddy Current Brake

Formalizes the Banach fixed-point construction $\mathcal F_{\delta, R} : \mathcal S_{\delta, R}
\to \mathcal S_{\delta, R}$ from Proposition `prop:local_solvability_integral_system`
(`paper_weak.tex`, lines 2714–2996), yielding both single-point
local existence and uniform-timestep continuation bounds.

Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_05606

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti (EvolutionSpace)
open TauCeti.Semigroups (StronglyContinuousSemigroup ContractionSemigroup)
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. State Space, Closed Ball, and Picard Step Operator -/
section PicardDef

/-- Continuous trajectory pair $(B, L) \in C([0, \delta]; X_B) \times C([0, \delta]; \mathbb{R})$
equipped with the product norm $\|(B, L)\|_\delta = \max\{\|B\|_\infty, \|L\|_\infty\}$. -/
abbrev PicardState {m : ℕ} (b : EddyCurrentBrake m) (δ : ℝ) :=
  C(Icc 0 δ, MagneticEnergySpace b) × C(Icc 0 δ, ℝ)

/-- Closed ball $\mathcal S_{\delta, R} := \{p \in C([0, \delta]; X_B) \times C([0, \delta];
\mathbb{R}) : \|p\|_\delta \le 2 R\}$. -/
def picardBall {m : ℕ} (b : EddyCurrentBrake m) (δ R : ℝ) : Set (PicardState b δ) :=
  Metric.closedBall 0 (2 * R)

lemma mem_picardBall_iff {m : ℕ} {b : EddyCurrentBrake m} {δ R : ℝ} {p : PicardState b δ} :
    p ∈ picardBall b δ R ↔ ‖p‖ ≤ 2 * R := by
  simp [picardBall, dist_eq_norm]

private lemma comp_memLp_fun {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure ℝ} (L : U →L[ℝ] V) {v : ℝ → U}
    (hv : MemLp v 2 μ) : MemLp (fun τ ↦ L (v τ)) 2 μ := L.comp_memLp' hv

private lemma intervalIntegrable_Ioo_mono {f : ℝ → ℝ} {a b c d : ℝ} (h : IntegrableOn f (Ioo a b))
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr (h.mono_set (Ioo_subset_Ioo hac hdb))

private lemma memLp_diskVelocityCross_comp {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (magCont : C(Icc 0 δ, MagneticEnergySpace b)) (angMom : C(Icc 0 δ, ℝ)) :
    MemLp (fun t : ℝ ↦ diskVelocityCrossL b (angMom (Set.projIcc 0 δ hδ.le t))
      (magCont (Set.projIcc 0 δ hδ.le t))) 2 (volume.restrict (Ioo 0 δ)) :=
  (Continuous.continuousOn
    (((diskVelocityCrossL b).continuous.comp
      (angMom.continuous.comp continuous_projIcc)).clm_apply
      (magCont.continuous.comp continuous_projIcc)) |>.memLp_top_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top

private lemma memLp_top_diskVelocityCross_comp {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ}
    (hδ : 0 < δ) (magCont : C(Icc 0 δ, MagneticEnergySpace b)) (angMom : C(Icc 0 δ, ℝ)) :
    MemLp (fun t : ℝ ↦ diskVelocityCrossL b (angMom (Set.projIcc 0 δ hδ.le t))
      (magCont (Set.projIcc 0 δ hδ.le t))) ∞ (volume.restrict (Ioo 0 δ)) :=
  Continuous.continuousOn
    (((diskVelocityCrossL b).continuous.comp
      (angMom.continuous.comp continuous_projIcc)).clm_apply
      (magCont.continuous.comp continuous_projIcc)) |>.memLp_top_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self

private lemma integrableOn_torque_comp {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (magVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ)))
    (magCont : C(Icc 0 δ, MagneticEnergySpace b)) :
    IntegrableOn (fun τ ↦ torqueMap b (magCont (Set.projIcc 0 δ hδ.le τ))
      (diskCurrentObsL b (magVal τ))) (Ioo 0 δ) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 δ)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨c_T, hc_T, hbd⟩ := exists_torqueMap_bound b
  let gB : ℝ → MagneticEnergySpace b := fun τ ↦ magCont (Set.projIcc 0 δ hδ.le τ)
  have hgB : Continuous gB := magCont.continuous.comp continuous_projIcc
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hgB.continuousOn
  have hJd := (diskCurrentObsL b).comp_memLp' (Lp.memLp magVal)
  refine ((hJd.integrable one_le_two).norm.const_mul (c_T * max MB 0)).mono'
    ((((torqueMap b).continuous.comp continuous_fst).clm_apply
      continuous_snd).comp_aestronglyMeasurable
      (hgB.aestronglyMeasurable.prodMk hJd.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [Real.norm_eq_abs]
  exact (hbd _ _).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hMB τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left _ _)) hc_T.le)
    (norm_nonneg _)

private lemma continuous_primitive_of_integrableOn_Ioo {δ : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 δ) volume) :
    Continuous fun t : Icc 0 δ ↦ ∫ τ in (0 : ℝ)..(t : ℝ), f τ := by
  have hind : Integrable ((Ioo 0 δ).indicator f) volume := hf.integrable_indicator measurableSet_Ioo
  have hcont : Continuous fun x : ℝ ↦ ∫ τ in (0 : ℝ)..x, (Ioo 0 δ).indicator f τ :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hind.intervalIntegrable) 0
  refine (hcont.comp continuous_subtype_val).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  exact Set.indicator_of_mem (s := Ioo 0 δ) ⟨hτ.1, hτ.2.trans_le t.2.2⟩ f

/-- MQS `EvolutionSpace` response associated with a candidate trajectory pair $p = (b, \ell)$. -/
def picardMagSol {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m) {δ : ℝ} (hδ : 0 < δ)
    (B₀ : MagneticEnergySpace b) (p : PicardState b δ) :
    EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ :=
  homogeneousMQSSol b hδ B₀ +
    forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ) +
    forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2)

/-- Continuous magnetic output component of the Picard operator $\mathcal F_{\delta, R}$. -/
def picardMagCont {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m) {δ : ℝ} (hδ : 0 < δ)
    (B₀ : MagneticEnergySpace b) (p : PicardState b δ) : C(Icc 0 δ, MagneticEnergySpace b) :=
  mqsCont b hδ (homogeneousMQSSol b hδ B₀) +
    mqsCont b hδ (forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ)) +
    mqsCont b hδ (forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2))

private lemma ev_toCont_add_aux {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} {T : ℝ} (hT : 0 < T) (u₁ u₂ : EvolutionSpace ι 0 T) (g₁ g₂ : C(Icc 0 T, H))
    (h1 : (fun τ ↦ ι (EvolutionSpace.value u₁ τ)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun τ ↦ g₁ (Set.projIcc 0 T hT.le τ))
    (h2 : (fun τ ↦ ι (EvolutionSpace.value u₂ τ)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun τ ↦ g₂ (Set.projIcc 0 T hT.le τ)) :
    EvolutionSpace.toContinuousMap hT (u₁ + u₂) = g₁ + g₂ := by
  refine (EvolutionSpace.toContinuousMap_eq_iff hT (u₁ + u₂) (g₁ + g₂)).mpr ?_
  rw [EvolutionSpace.value_add]
  filter_upwards [h1, h2, Lp.coeFn_add (EvolutionSpace.value u₁) (EvolutionSpace.value u₂)]
    with _ ht1 ht2 hv
  rw [hv, Pi.add_apply, map_add, ht1, ht2, ContinuousMap.add_apply]

private lemma ev_toCont_sub_aux {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} {T : ℝ} (hT : 0 < T) (u₁ u₂ : EvolutionSpace ι 0 T) (g₁ g₂ : C(Icc 0 T, H))
    (h1 : (fun τ ↦ ι (EvolutionSpace.value u₁ τ)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun τ ↦ g₁ (Set.projIcc 0 T hT.le τ))
    (h2 : (fun τ ↦ ι (EvolutionSpace.value u₂ τ)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun τ ↦ g₂ (Set.projIcc 0 T hT.le τ)) :
    EvolutionSpace.toContinuousMap hT (u₁ - u₂) = g₁ - g₂ := by
  refine (EvolutionSpace.toContinuousMap_eq_iff hT (u₁ - u₂) (g₁ - g₂)).mpr ?_
  rw [EvolutionSpace.value_sub]
  filter_upwards [h1, h2, Lp.coeFn_sub (EvolutionSpace.value u₁) (EvolutionSpace.value u₂)]
    with _ ht1 ht2 hv
  rw [hv, Pi.sub_apply, map_sub, ht1, ht2, ContinuousMap.sub_apply]

private lemma ev_toCont_add3_aux {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} {T : ℝ} (hT : 0 < T) (u₁ u₂ u₃ : EvolutionSpace ι 0 T) :
    EvolutionSpace.toContinuousMap hT (u₁ + u₂ + u₃) =
      EvolutionSpace.toContinuousMap hT u₁ + EvolutionSpace.toContinuousMap hT u₂ +
        EvolutionSpace.toContinuousMap hT u₃ := by
  have h12 := ev_toCont_add_aux hT u₁ u₂
    (EvolutionSpace.toContinuousMap hT u₁) (EvolutionSpace.toContinuousMap hT u₂)
    (EvolutionSpace.value_ae_eq_toContinuousMap hT u₁)
    (EvolutionSpace.value_ae_eq_toContinuousMap hT u₂)
  exact (ev_toCont_add_aux hT (u₁ + u₂) u₃
    (EvolutionSpace.toContinuousMap hT (u₁ + u₂)) (EvolutionSpace.toContinuousMap hT u₃)
    (EvolutionSpace.value_ae_eq_toContinuousMap hT (u₁ + u₂))
    (EvolutionSpace.value_ae_eq_toContinuousMap hT u₃)).trans
    (congrArg (· + EvolutionSpace.toContinuousMap hT u₃) h12)

private lemma ev_toCont_sub_self_aux {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} {T : ℝ} (hT : 0 < T) (u₁ u₂ : EvolutionSpace ι 0 T) :
    EvolutionSpace.toContinuousMap hT u₁ - EvolutionSpace.toContinuousMap hT u₂ =
      EvolutionSpace.toContinuousMap hT (u₁ - u₂) :=
  (ev_toCont_sub_aux hT u₁ u₂
    (EvolutionSpace.toContinuousMap hT u₁) (EvolutionSpace.toContinuousMap hT u₂)
    (EvolutionSpace.value_ae_eq_toContinuousMap hT u₁)
    (EvolutionSpace.value_ae_eq_toContinuousMap hT u₂)).symm

private lemma ev_value_add3 {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {T : ℝ} (u₁ u₂ u₃ : EvolutionSpace ι 0 T) :
    EvolutionSpace.value (u₁ + u₂ + u₃) =
      EvolutionSpace.value u₁ + EvolutionSpace.value u₂ + EvolutionSpace.value u₃ := by
  rw [EvolutionSpace.value_add, EvolutionSpace.value_add]

private lemma ev_value_sub_eq {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {T : ℝ} (u₁ u₂ : EvolutionSpace ι 0 T) :
    EvolutionSpace.value u₁ - EvolutionSpace.value u₂ =
      EvolutionSpace.value (u₁ - u₂) :=
  (EvolutionSpace.value_sub u₁ u₂).symm

theorem picardMagCont_eq_toContinuousMap {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (p : PicardState b δ) :
    picardMagCont b inp hδ B₀ p =
      EvolutionSpace.toContinuousMap hδ (picardMagSol b inp hδ B₀ p) := by
  let u₁ := homogeneousMQSSol b hδ B₀
  let u₂ := forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ)
  let u₃ := forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2)
  calc picardMagCont b inp hδ B₀ p
      = mqsCont b hδ u₁ + mqsCont b hδ u₂ + mqsCont b hδ u₃ := rfl
    _ = EvolutionSpace.toContinuousMap hδ u₁ + EvolutionSpace.toContinuousMap hδ u₂ +
          EvolutionSpace.toContinuousMap hδ u₃ :=
        congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (mqsCont_def b hδ u₁) (mqsCont_def b hδ u₂))
          (mqsCont_def b hδ u₃)
    _ = EvolutionSpace.toContinuousMap hδ (u₁ + u₂ + u₃) := (ev_toCont_add3_aux hδ u₁ u₂ u₃).symm
    _ = EvolutionSpace.toContinuousMap hδ (picardMagSol b inp hδ B₀ p) := rfl

private lemma picardMagSol_sub {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (p₁ p₂ : PicardState b δ) :
    picardMagSol b inp hδ B₀ p₁ - picardMagSol b inp hδ B₀ p₂ =
      forcedDiskMQSSol b hδ ((memLp_diskVelocityCross_comp b hδ p₁.1 p₁.2).sub
        (memLp_diskVelocityCross_comp b hδ p₂.1 p₂.2)) := by
  unfold picardMagSol
  rw [add_sub_add_left_eq_sub, forcedDiskMQSSol_sub]

private lemma picardMagCont_sub {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (p₁ p₂ : PicardState b δ) :
    picardMagCont b inp hδ B₀ p₁ - picardMagCont b inp hδ B₀ p₂ =
      mqsCont b hδ (forcedDiskMQSSol b hδ ((memLp_diskVelocityCross_comp b hδ p₁.1 p₁.2).sub
        (memLp_diskVelocityCross_comp b hδ p₂.1 p₂.2))) := by
  calc picardMagCont b inp hδ B₀ p₁ - picardMagCont b inp hδ B₀ p₂
      = EvolutionSpace.toContinuousMap hδ (picardMagSol b inp hδ B₀ p₁) -
          EvolutionSpace.toContinuousMap hδ (picardMagSol b inp hδ B₀ p₂) :=
        congrArg₂ (· - ·) (picardMagCont_eq_toContinuousMap b inp hδ B₀ p₁)
          (picardMagCont_eq_toContinuousMap b inp hδ B₀ p₂)
    _ = EvolutionSpace.toContinuousMap hδ
          (picardMagSol b inp hδ B₀ p₁ - picardMagSol b inp hδ B₀ p₂) :=
        ev_toCont_sub_self_aux hδ _ _
    _ = EvolutionSpace.toContinuousMap hδ
          (forcedDiskMQSSol b hδ ((memLp_diskVelocityCross_comp b hδ p₁.1 p₁.2).sub
            (memLp_diskVelocityCross_comp b hδ p₂.1 p₂.2))) :=
        congrArg (EvolutionSpace.toContinuousMap hδ) (picardMagSol_sub b inp hδ B₀ p₁ p₂)
    _ = mqsCont b hδ (forcedDiskMQSSol b hδ ((memLp_diskVelocityCross_comp b hδ p₁.1 p₁.2).sub
          (memLp_diskVelocityCross_comp b hδ p₂.1 p₂.2))) :=
        (mqsCont_def b hδ _).symm

/-- Continuous angular momentum output component of the Picard operator $\mathcal F_{\delta, R}$. -/
def picardAngMom {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m) {δ : ℝ} (hδ : 0 < δ)
    (B₀ : MagneticEnergySpace b) (L₀ : ℝ) (p : PicardState b δ) : C(Icc 0 δ, ℝ) :=
  ⟨fun t ↦ L₀ +
      (∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (picardMagCont b inp hδ B₀ p (Set.projIcc 0 δ hδ.le τ))
          (diskCurrentObsL b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p) τ))) +
      ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ,
    (continuous_const.add
      (continuous_primitive_of_integrableOn_Ioo
        (integrableOn_torque_comp b hδ _ (picardMagCont b inp hδ B₀ p)))).add
      (continuous_primitive_of_integrableOn_Ioo (inp.externalTorque_locL1 δ hδ))⟩

private lemma picardAngMom_apply {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m) {δ : ℝ}
    (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (L₀ : ℝ) (p : PicardState b δ) (t : Icc 0 δ) :
    picardAngMom b inp hδ B₀ L₀ p t =
      L₀ +
        (∫ τ in (0 : ℝ)..(t : ℝ),
          torqueMap b (picardMagCont b inp hδ B₀ p (Set.projIcc 0 δ hδ.le τ))
            (diskCurrentObsL b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p) τ))) +
        ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ :=
  rfl

/-- Picard fixed-point map $\mathcal F_{\delta, R}(b, \ell) = (B, L)$
(`paper_weak.tex`, lines 2780–2800). -/
def picardStep {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m) {δ : ℝ} (hδ : 0 < δ)
    (B₀ : MagneticEnergySpace b) (L₀ : ℝ) (p : PicardState b δ) : PicardState b δ :=
  (picardMagCont b inp hδ B₀ p, picardAngMom b inp hδ B₀ L₀ p)

end PicardDef

/-! ### 2. Equivalence Between Picard Fixed Points and `CoupledVoCSolution` -/
section PicardFixedEquiv

private lemma intervalIntegrable_extrapolated_realOperator {m : ℕ} (b : EddyCurrentBrake m)
    {T : ℝ} {f : ℝ → StrongDual ℝ (FiniteDissipationSpace b)}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) {a b' t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b') (hb : b' ≤ T) :
    IntervalIntegrable (fun τ ↦
      (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator (t - τ) (f τ))
      volume a b' := by
  let S := (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmeas : AEStronglyMeasurable (fun τ ↦ S.realOperator (t - τ) (f τ))
      (volume.restrict (Ioo 0 T)) :=
    hf.aestronglyMeasurable.apply_of_forall_of_continuousAt
      (g := fun τ ℓ ↦ S.realOperator (t - τ) ℓ)
      (fun ℓ ↦ ((S.continuous_realOperator_apply ℓ).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun τ ↦ (S.realOperator (t - τ)).continuous.continuousAt)
  have hint : IntegrableOn (fun τ ↦ S.realOperator (t - τ) (f τ)) (Ioo 0 T) :=
    (hf.integrable one_le_two).norm.mono' hmeas <| Eventually.of_forall fun τ ↦
      ((S.realOperator (t - τ)).le_opNorm _).trans <| by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((mqsExtrapolatedSemigroup b).contracting_real (t - τ)) (norm_nonneg _)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (hint.mono_set (Ioo_subset_Ioo ha hb))

private lemma gelfandEmbedL_picardMagCont {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (p : PicardState b δ) (t : Icc 0 δ) :
    FiniteDissipationSpace.gelfandEmbedL b (picardMagCont b inp hδ B₀ p t) =
      FiniteDissipationSpace.gelfandEmbedL b
        ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (t : ℝ) B₀) +
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (emInputL b (inp.coilCurrent τ) +
            diskInputL b (diskVelocityCrossL b (p.2 (Set.projIcc 0 δ hδ.le τ))
              (p.1 (Set.projIcc 0 δ hδ.le τ)))) := by
  let g₁ := mqsCont b hδ (homogeneousMQSSol b hδ B₀)
  let g₂ := mqsCont b hδ (forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ))
  let g₃ := mqsCont b hδ (forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2))
  have hdef : picardMagCont b inp hδ B₀ p t = g₁ t + g₂ t + g₃ t := rfl
  have h1 : FiniteDissipationSpace.gelfandEmbedL b (g₁ t) =
      FiniteDissipationSpace.gelfandEmbedL b
        ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (t : ℝ) B₀) := by
    dsimp only [g₁]
    rw [mqsCont_def, homogeneousMQSSol_toContinuousMap]
  have h2 : FiniteDissipationSpace.gelfandEmbedL b (g₂ t) =
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (emInputL b (inp.coilCurrent τ)) := by
    dsimp only [g₂]
    rw [mqsCont_def, forcedEmMQSSol_voc]
  have h3 : FiniteDissipationSpace.gelfandEmbedL b (g₃ t) =
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (diskInputL b (diskVelocityCrossL b (p.2 (Set.projIcc 0 δ hδ.le τ))
            (p.1 (Set.projIcc 0 δ hδ.le τ)))) := by
    dsimp only [g₃]
    rw [mqsCont_def, forcedDiskMQSSol_voc]
  have hint :
      (∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (emInputL b (inp.coilCurrent τ))) +
      (∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (diskInputL b (diskVelocityCrossL b (p.2 (Set.projIcc 0 δ hδ.le τ))
            (p.1 (Set.projIcc 0 δ hδ.le τ))))) =
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (emInputL b (inp.coilCurrent τ) +
            diskInputL b (diskVelocityCrossL b (p.2 (Set.projIcc 0 δ hδ.le τ))
              (p.1 (Set.projIcc 0 δ hδ.le τ)))) := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_extrapolated_realOperator b
        (comp_memLp_fun (emInputL b) (inp.coilCurrent_locL2 δ hδ)) le_rfl t.2.1 t.2.2)
      (intervalIntegrable_extrapolated_realOperator b
        (comp_memLp_fun (diskInputL b) (memLp_diskVelocityCross_comp b hδ p.1 p.2))
        le_rfl t.2.1 t.2.2)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [map_add]
  have h12 : FiniteDissipationSpace.gelfandEmbedL b (g₁ t + g₂ t) =
      FiniteDissipationSpace.gelfandEmbedL b (g₁ t) +
        FiniteDissipationSpace.gelfandEmbedL b (g₂ t) := map_add _ _ _
  have h123 : FiniteDissipationSpace.gelfandEmbedL b (g₁ t + g₂ t + g₃ t) =
      FiniteDissipationSpace.gelfandEmbedL b (g₁ t + g₂ t) +
        FiniteDissipationSpace.gelfandEmbedL b (g₃ t) := map_add _ _ _
  calc FiniteDissipationSpace.gelfandEmbedL b (picardMagCont b inp hδ B₀ p t)
      = FiniteDissipationSpace.gelfandEmbedL b (g₁ t + g₂ t + g₃ t) := rfl
    _ = FiniteDissipationSpace.gelfandEmbedL b (g₁ t) +
          FiniteDissipationSpace.gelfandEmbedL b (g₂ t) +
          FiniteDissipationSpace.gelfandEmbedL b (g₃ t) := by rw [h123, h12]
    _ = FiniteDissipationSpace.gelfandEmbedL b
          ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (t : ℝ) B₀) +
        ((∫ τ in (0 : ℝ)..(t : ℝ),
            (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
              (emInputL b (inp.coilCurrent τ))) +
          ∫ τ in (0 : ℝ)..(t : ℝ),
            (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
              (diskInputL b (diskVelocityCrossL b (p.2 (Set.projIcc 0 δ hδ.le τ))
                (p.1 (Set.projIcc 0 δ hδ.le τ))))) := by
        rw [h1, h2, h3, add_assoc]
    _ = _ := congrArg (_ + ·) hint

/-- Every fixed point of `picardStep` constructs a `CoupledVoCSolution` on $[0, \delta]$. -/
def coupledVoCSolution_of_picardFixed {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (L₀ : ℝ) {p : PicardState b δ}
    (hp : picardStep b inp hδ B₀ L₀ p = p) :
    CoupledVoCSolution b inp hδ B₀ L₀ where
  magVal := EvolutionSpace.value (picardMagSol b inp hδ B₀ p)
  magCont := p.1
  mag_compat := by
    have hp1 : picardMagCont b inp hδ B₀ p = p.1 := congrArg Prod.fst hp
    filter_upwards [EvolutionSpace.value_ae_eq_toContinuousMap hδ (picardMagSol b inp hδ B₀ p)]
      with τ hτ
    rw [hτ, ← picardMagCont_eq_toContinuousMap, hp1]
  angMom := p.2
  voc_mag := fun t ↦ by
    have hp1 : picardMagCont b inp hδ B₀ p = p.1 := congrArg Prod.fst hp
    conv_lhs => rw [← hp1]
    exact gelfandEmbedL_picardMagCont b inp hδ B₀ p t
  voc_angMom := fun t ↦ by
    have hp1 : picardMagCont b inp hδ B₀ p = p.1 := congrArg Prod.fst hp
    have hp2 : picardAngMom b inp hδ B₀ L₀ p = p.2 := congrArg Prod.snd hp
    conv_lhs => rw [← hp2]
    change L₀ + (∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (picardMagCont b inp hδ B₀ p (Set.projIcc 0 δ hδ.le τ))
          (diskCurrentObsL b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p) τ))) +
      ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ = _
    rw [hp1]

/-- Every `CoupledVoCSolution` on $[0, \delta]$ is a fixed point of `picardStep`. -/
theorem picardFixed_of_coupledVoCSolution {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {δ : ℝ} {hδ : 0 < δ} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (sol : CoupledVoCSolution b inp hδ B₀ L₀) :
    picardStep b inp hδ B₀ L₀ (sol.magCont, sol.angMom) = (sol.magCont, sol.angMom) := by
  have hp1 : picardMagCont b inp hδ B₀ (sol.magCont, sol.angMom) = sol.magCont := by
    refine ContinuousMap.ext fun t ↦ FiniteDissipationSpace.gelfandEmbedL_injective b ?_
    have hg := gelfandEmbedL_picardMagCont b inp hδ B₀ (sol.magCont, sol.angMom) t
    dsimp only at hg
    exact hg.trans (sol.voc_mag t).symm
  have hval : EvolutionSpace.value (picardMagSol b inp hδ B₀ (sol.magCont, sol.angMom)) =
      sol.magVal := Lp.ext <| by
    filter_upwards [EvolutionSpace.value_ae_eq_toContinuousMap hδ
        (picardMagSol b inp hδ B₀ (sol.magCont, sol.angMom)),
      sol.mag_compat] with τ h1 h2
    rw [← picardMagCont_eq_toContinuousMap, hp1] at h1
    exact FiniteDissipationSpace.fieldL_injective b (h1.trans h2.symm)
  have hp2 : picardAngMom b inp hδ B₀ L₀ (sol.magCont, sol.angMom) = sol.angMom := by
    refine ContinuousMap.ext fun t ↦ ?_
    change L₀ + (∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (picardMagCont b inp hδ B₀ (sol.magCont, sol.angMom)
          (Set.projIcc 0 δ hδ.le τ))
          (diskCurrentObsL b (EvolutionSpace.value
            (picardMagSol b inp hδ B₀ (sol.magCont, sol.angMom)) τ))) +
      ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ = _
    rw [hp1, hval, sol.voc_angMom t]
  exact Prod.ext hp1 hp2

end PicardFixedEquiv

/-! ### 3. Self-Mapping, Strict Contraction, and Uniform Local Solvability -/
section PicardContraction

/-- Canonical input--output constant $c_{\mathrm{bio}} > 0$ from `basic_input_output_estimates`. -/
def picardInputConst {m : ℕ} (b : EddyCurrentBrake m) : ℝ :=
  Classical.choose (basic_input_output_estimates b)

theorem picardInputConst_pos {m : ℕ} (b : EddyCurrentBrake m) : 0 < picardInputConst b :=
  (Classical.choose_spec (basic_input_output_estimates b)).1

theorem picardInputConst_spec {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ) :
    (∀ B₀ : MagneticEnergySpace b,
      ‖mqsCont b hδ (homogeneousMQSSol b hδ B₀)‖ ≤ ‖B₀‖ ∧
      ‖reconstructDiskCurr b (EvolutionSpace.value (homogeneousMQSSol b hδ B₀))‖ ≤
        picardInputConst b * ‖B₀‖) ∧
    (∀ (v : ℝ → L2On b.geom.disk) (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))),
      ‖mqsCont b hδ (forcedDiskMQSSol b hδ hv)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedDiskMQSSol b hδ hv))‖ ≤
        picardInputConst b * ‖hv.toLp v‖) ∧
    (∀ (v : ℝ → EuclideanSpace ℝ (Fin m)) (hv : MemLp v 2 (volume.restrict (Ioo 0 δ))),
      ‖mqsCont b hδ (forcedEmMQSSol b hδ hv)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedEmMQSSol b hδ hv))‖ ≤
        picardInputConst b * ‖hv.toLp v‖) ∧
    (∀ (v : ℝ → L2On b.geom.disk), MemLp v ∞ (volume.restrict (Ioo 0 δ)) →
      ∀ (hv2 : MemLp v 2 (volume.restrict (Ioo 0 δ))),
      ‖mqsCont b hδ (forcedDiskMQSSol b hδ hv2)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedDiskMQSSol b hδ hv2))‖ ≤
        picardInputConst b * Real.sqrt δ * (eLpNorm v ∞ (volume.restrict (Ioo 0 δ))).toReal) ∧
    (∀ (v : ℝ → EuclideanSpace ℝ (Fin m)), MemLp v ∞ (volume.restrict (Ioo 0 δ)) →
      ∀ (hv2 : MemLp v 2 (volume.restrict (Ioo 0 δ))),
      ‖mqsCont b hδ (forcedEmMQSSol b hδ hv2)‖ +
        ‖reconstructDiskCurr b (EvolutionSpace.value (forcedEmMQSSol b hδ hv2))‖ ≤
        picardInputConst b * Real.sqrt δ * (eLpNorm v ∞ (volume.restrict (Ioo 0 δ))).toReal) :=
  (Classical.choose_spec (basic_input_output_estimates b)).2 hδ

private lemma eLpNorm_diskVelocityCross_le {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    {c_v : ℝ} (hc_v : 0 < c_v)
    (hbd_v : ∀ (L : ℝ) (B : MagneticEnergySpace b), ‖diskVelocityCrossL b L B‖ ≤ c_v * |L| * ‖B‖)
    (magCont : C(Icc 0 δ, MagneticEnergySpace b)) (angMom : C(Icc 0 δ, ℝ)) :
    (eLpNorm (fun t : ℝ ↦ diskVelocityCrossL b (angMom (Set.projIcc 0 δ hδ.le t))
      (magCont (Set.projIcc 0 δ hδ.le t))) ∞ (volume.restrict (Ioo 0 δ))).toReal ≤
      c_v * ‖angMom‖ * ‖magCont‖ := by
  have hinf := memLp_top_diskVelocityCross_comp b hδ magCont angMom
  rw [eLpNorm_exponent_top hinf.aestronglyMeasurable]
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      ‖diskVelocityCrossL b (angMom (Set.projIcc 0 δ hδ.le t))
        (magCont (Set.projIcc 0 δ hδ.le t))‖ₑ ≤
        ENNReal.ofReal (c_v * ‖angMom‖ * ‖magCont‖) := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal <|
      (hbd_v _ _).trans <| mul_le_mul
        (mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _).symm.trans_le (angMom.norm_coe_le_norm _)) hc_v.le)
        (magCont.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (essSup_le_of_ae_le _ hbound)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma eLpNorm_diskVelocityCross_sub_le {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ}
    (hδ : 0 < δ) {c_v : ℝ} (hc_v : 0 < c_v)
    (hbd_v : ∀ (L : ℝ) (B : MagneticEnergySpace b), ‖diskVelocityCrossL b L B‖ ≤ c_v * |L| * ‖B‖)
    (p₁ p₂ : PicardState b δ) :
    (eLpNorm ((fun t : ℝ ↦ diskVelocityCrossL b (p₁.2 (Set.projIcc 0 δ hδ.le t))
        (p₁.1 (Set.projIcc 0 δ hδ.le t))) -
      (fun t : ℝ ↦ diskVelocityCrossL b (p₂.2 (Set.projIcc 0 δ hδ.le t))
        (p₂.1 (Set.projIcc 0 δ hδ.le t)))) ∞ (volume.restrict (Ioo 0 δ))).toReal ≤
      c_v * (‖p₁.1‖ + ‖p₂.2‖) * dist p₁ p₂ := by
  have hinf := (memLp_top_diskVelocityCross_comp b hδ p₁.1 p₁.2).sub
    (memLp_top_diskVelocityCross_comp b hδ p₂.1 p₂.2)
  rw [eLpNorm_exponent_top hinf.aestronglyMeasurable]
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo 0 δ),
      ‖((fun s : ℝ ↦ diskVelocityCrossL b (p₁.2 (Set.projIcc 0 δ hδ.le s))
          (p₁.1 (Set.projIcc 0 δ hδ.le s))) -
        (fun s : ℝ ↦ diskVelocityCrossL b (p₂.2 (Set.projIcc 0 δ hδ.le s))
          (p₂.1 (Set.projIcc 0 δ hδ.le s)))) t‖ₑ ≤
        ENNReal.ofReal (c_v * (‖p₁.1‖ + ‖p₂.2‖) * dist p₁ p₂) := by
    refine Eventually.of_forall fun t ↦ ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    let s := Set.projIcc 0 δ hδ.le t
    have hsplit : diskVelocityCrossL b (p₁.2 s) (p₁.1 s) - diskVelocityCrossL b (p₂.2 s) (p₂.1 s) =
        diskVelocityCrossL b ((p₁.2 - p₂.2) s) (p₁.1 s) +
          diskVelocityCrossL b (p₂.2 s) ((p₁.1 - p₂.1) s) := by
      simp only [ContinuousMap.sub_apply, map_sub, sub_apply]; abel
    have hd1 : ‖(p₁.1 - p₂.1) s‖ ≤ dist p₁ p₂ :=
      ((p₁.1 - p₂.1).norm_coe_le_norm s).trans <| by
        rw [dist_eq_norm]; exact le_max_left _ _
    have hd2 : |(p₁.2 - p₂.2) s| ≤ dist p₁ p₂ :=
      ((p₁.2 - p₂.2).norm_coe_le_norm s).trans <| by
        rw [dist_eq_norm]; exact le_max_right _ _
    calc ‖diskVelocityCrossL b (p₁.2 s) (p₁.1 s) - diskVelocityCrossL b (p₂.2 s) (p₂.1 s)‖
        ≤ ‖diskVelocityCrossL b ((p₁.2 - p₂.2) s) (p₁.1 s)‖ +
            ‖diskVelocityCrossL b (p₂.2 s) ((p₁.1 - p₂.1) s)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ c_v * |(p₁.2 - p₂.2) s| * ‖p₁.1 s‖ + c_v * |p₂.2 s| * ‖(p₁.1 - p₂.1) s‖ :=
          add_le_add (hbd_v _ _) (hbd_v _ _)
      _ ≤ c_v * dist p₁ p₂ * ‖p₁.1‖ + c_v * ‖p₂.2‖ * dist p₁ p₂ :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hd2 hc_v.le) (p₁.1.norm_coe_le_norm s)
              (norm_nonneg _) (mul_nonneg hc_v.le dist_nonneg))
            (mul_le_mul (mul_le_mul_of_nonneg_left (p₂.2.norm_coe_le_norm s) hc_v.le) hd1
              (norm_nonneg _) (mul_nonneg hc_v.le (norm_nonneg _)))
      _ = c_v * (‖p₁.1‖ + ‖p₂.2‖) * dist p₁ p₂ := by ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (essSup_le_of_ae_le _ hbound)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma reconstructDiskCurr_add {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ}
    (u₁ u₂ : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ))) :
    reconstructDiskCurr b (u₁ + u₂) = reconstructDiskCurr b u₁ + reconstructDiskCurr b u₂ :=
  Lp.ext <| by
    filter_upwards [reconstructDiskCurr_apply_ae b (u₁ + u₂),
      reconstructDiskCurr_apply_ae b u₁, reconstructDiskCurr_apply_ae b u₂,
      Lp.coeFn_add (reconstructDiskCurr b u₁) (reconstructDiskCurr b u₂),
      Lp.coeFn_add u₁ u₂] with _ h12 h1 h2 hadd hu
    rw [h12, hadd, Pi.add_apply, h1, h2, hu, Pi.add_apply, map_add]

private lemma reconstructDiskCurr_sub {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ}
    (u₁ u₂ : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ))) :
    reconstructDiskCurr b (u₁ - u₂) = reconstructDiskCurr b u₁ - reconstructDiskCurr b u₂ :=
  Lp.ext <| by
    filter_upwards [reconstructDiskCurr_apply_ae b (u₁ - u₂),
      reconstructDiskCurr_apply_ae b u₁, reconstructDiskCurr_apply_ae b u₂,
      Lp.coeFn_sub (reconstructDiskCurr b u₁) (reconstructDiskCurr b u₂),
      Lp.coeFn_sub u₁ u₂] with _ h12 h1 h2 hsub hu
    rw [h12, hsub, Pi.sub_apply, h1, h2, hu, Pi.sub_apply, map_sub]

private lemma diskCurr_picardMagSol_triangle {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (p : PicardState b δ) :
    ‖reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p))‖ ≤
      ‖reconstructDiskCurr b (EvolutionSpace.value (homogeneousMQSSol b hδ B₀))‖ +
      ‖reconstructDiskCurr b (EvolutionSpace.value
        (forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ)))‖ +
      ‖reconstructDiskCurr b (EvolutionSpace.value
        (forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2)))‖ := by
  have h1 : reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p)) =
      reconstructDiskCurr b (EvolutionSpace.value (homogeneousMQSSol b hδ B₀)) +
      reconstructDiskCurr b (EvolutionSpace.value
        (forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ))) +
      reconstructDiskCurr b (EvolutionSpace.value
        (forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2))) := by
    let u₁ := homogeneousMQSSol b hδ B₀
    let u₂ := forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ)
    let u₃ := forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2)
    let J₁ := reconstructDiskCurr b (EvolutionSpace.value u₁)
    let J₂ := reconstructDiskCurr b (EvolutionSpace.value u₂)
    let J₃ := reconstructDiskCurr b (EvolutionSpace.value u₃)
    have hv : EvolutionSpace.value (u₁ + u₂ + u₃) =
        EvolutionSpace.value u₁ + EvolutionSpace.value u₂ + EvolutionSpace.value u₃ :=
      ev_value_add3 u₁ u₂ u₃
    calc reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p))
        = reconstructDiskCurr b (EvolutionSpace.value (u₁ + u₂ + u₃)) := rfl
      _ = reconstructDiskCurr b
            (EvolutionSpace.value u₁ + EvolutionSpace.value u₂ + EvolutionSpace.value u₃) :=
          congrArg (reconstructDiskCurr b) hv
      _ = reconstructDiskCurr b (EvolutionSpace.value u₁ + EvolutionSpace.value u₂) + J₃ :=
          reconstructDiskCurr_add b _ _
      _ = J₁ + J₂ + J₃ := congrArg (· + J₃) (reconstructDiskCurr_add b _ _)
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

private lemma diskCurr_picardMagSol_sub {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (p₁ p₂ : PicardState b δ) :
    reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₁)) -
      reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₂)) =
    reconstructDiskCurr b (EvolutionSpace.value
      (forcedDiskMQSSol b hδ ((memLp_diskVelocityCross_comp b hδ p₁.1 p₁.2).sub
        (memLp_diskVelocityCross_comp b hδ p₂.1 p₂.2)))) := by
  have hv : EvolutionSpace.value (picardMagSol b inp hδ B₀ p₁) -
      EvolutionSpace.value (picardMagSol b inp hδ B₀ p₂) =
      EvolutionSpace.value
        (forcedDiskMQSSol b hδ ((memLp_diskVelocityCross_comp b hδ p₁.1 p₁.2).sub
          (memLp_diskVelocityCross_comp b hδ p₂.1 p₂.2))) :=
    (ev_value_sub_eq _ _).trans
      (congrArg EvolutionSpace.value (picardMagSol_sub b inp hδ B₀ p₁ p₂))
  rw [← reconstructDiskCurr_sub, hv]

private lemma integrableOn_torqueMap_lp {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (B : C(Icc 0 δ, MagneticEnergySpace b))
    (J : Lp (L2On b.geom.disk) 2 (volume.restrict (Ioo 0 δ))) :
    IntegrableOn (fun τ ↦ torqueMap b (B (Set.projIcc 0 δ hδ.le τ)) (J τ))
      (Ioo 0 δ) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 δ)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨c_T, hc_T, hbd_T⟩ := exists_torqueMap_bound b
  let gB : ℝ → MagneticEnergySpace b := fun τ ↦ B (Set.projIcc 0 δ hδ.le τ)
  have hgB : Continuous gB := B.continuous.comp continuous_projIcc
  have hJ_int : Integrable (fun τ ↦ ‖J τ‖) (volume.restrict (Ioo 0 δ)) :=
    (Lp.memLp J).norm.integrable one_le_two
  refine (hJ_int.const_mul (c_T * ‖B‖)).mono'
    ((((torqueMap b).continuous.comp continuous_fst).clm_apply
      continuous_snd).comp_aestronglyMeasurable
      (hgB.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable J))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
  rw [Real.norm_eq_abs]
  exact (hbd_T _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (B.norm_coe_le_norm _) hc_T.le) (norm_nonneg _))

private lemma intervalIntegral_torque_bound {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    {c_T : ℝ} (hc_T : 0 < c_T)
    (hbd_T : ∀ B J, |torqueMap b B J| ≤ c_T * ‖B‖ * ‖J‖)
    (B : C(Icc 0 δ, MagneticEnergySpace b))
    (J : Lp (L2On b.geom.disk) 2 (volume.restrict (Ioo 0 δ))) (t : Icc 0 δ) :
    |∫ τ in (0 : ℝ)..(t : ℝ), torqueMap b (B (Set.projIcc 0 δ hδ.le τ)) (J τ)| ≤
      c_T * ‖B‖ * (Real.sqrt δ * ‖J‖) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 δ)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hsub : volume.restrict (Ioo 0 t.1) ≤ volume.restrict (Ioo 0 δ) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right t.2.2) le_rfl
  have hJ_int : Integrable (fun τ ↦ ‖J τ‖) (volume.restrict (Ioo 0 δ)) :=
    (Lp.memLp J).norm.integrable one_le_two
  have hT_int : Integrable (fun τ ↦ torqueMap b (B (Set.projIcc 0 δ hδ.le τ)) (J τ))
      (volume.restrict (Ioo 0 t.1)) :=
    (integrableOn_torqueMap_lp b hδ B J).mono_set (Ioo_subset_Ioo_right t.2.2)
  have hL1_L2 : ∫ τ in (0 : ℝ)..(t : ℝ), ‖J τ‖ ≤ Real.sqrt δ * ‖J‖ := by
    have h1 : ∫ τ in (0 : ℝ)..(t : ℝ), ‖J τ‖ ≤ ∫ τ in (0 : ℝ)..δ, ‖J τ‖ := by
      rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le hδ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set hJ_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo_right t.2.2))
    have h2 : ∫ τ in (0 : ℝ)..δ, ‖J τ‖ ≤ Real.sqrt δ * ‖J‖ := by
      refine (sq_le_sq₀ (intervalIntegral.integral_nonneg (μ := volume) hδ.le
        fun _ _ ↦ norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt hδ.le, lp_norm_sq_eq_integral,
        intervalIntegral.integral_of_le hδ.le, integral_Ioc_eq_integral_Ioo]
      let I₁ : ℝ := ∫ τ in Ioo 0 δ, ‖J τ‖
      let I₂ : ℝ := ∫ τ in Ioo 0 δ, ‖J τ‖ ^ 2
      change I₁ ^ 2 ≤ δ * I₂
      have hJ2_int : Integrable (fun τ ↦ ‖J τ‖ ^ 2) (volume.restrict (Ioo 0 δ)) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable J)).mp (Lp.memLp J)
      have hquad (c : ℝ) : 2 * c * I₁ ≤ I₂ + δ * c ^ 2 := by
        have hpt : ∀ τ, 2 * c * ‖J τ‖ ≤ ‖J τ‖ ^ 2 + c ^ 2 := fun τ ↦ by
          nlinarith [sq_nonneg (‖J τ‖ - c)]
        have hint_le := integral_mono_ae (hJ_int.const_mul (2 * c))
          (hJ2_int.add (integrable_const (c ^ 2))) (Eventually.of_forall hpt)
        change _ ≤ ∫ a in Ioo 0 δ, (‖J a‖ ^ 2 + c ^ 2) at hint_le
        have hadd := integral_add hJ2_int (integrable_const (c ^ 2))
        rw [integral_const_mul, hadd,
          setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hδ.le] at hint_le
        exact hint_le
      have hq := hquad (I₁ / δ)
      have hmul := mul_le_mul_of_nonneg_left hq hδ.le
      have h1' : δ * (2 * (I₁ / δ) * I₁) = 2 * I₁ ^ 2 := by field_simp
      have h2' : δ * (I₂ + δ * (I₁ / δ) ^ 2) = δ * I₂ + I₁ ^ 2 := by field_simp
      linarith
    exact h1.trans h2
  calc |∫ τ in (0 : ℝ)..(t : ℝ), torqueMap b (B (Set.projIcc 0 δ hδ.le τ)) (J τ)|
      ≤ ∫ τ in (0 : ℝ)..(t : ℝ), |torqueMap b (B (Set.projIcc 0 δ hδ.le τ)) (J τ)| :=
        intervalIntegral.abs_integral_le_integral_abs t.2.1
    _ ≤ ∫ τ in (0 : ℝ)..(t : ℝ), c_T * ‖B‖ * ‖J τ‖ := by
        refine intervalIntegral.integral_mono_on t.2.1
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1).mpr hT_int.abs)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1).mpr
            ((hJ_int.mono_measure hsub).const_mul _)) fun τ _ ↦ ?_
        exact (hbd_T (B (Set.projIcc 0 δ hδ.le τ)) (J τ)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (B.norm_coe_le_norm _) hc_T.le) (norm_nonneg _))
    _ = c_T * ‖B‖ * ∫ τ in (0 : ℝ)..(t : ℝ), ‖J τ‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ c_T * ‖B‖ * (Real.sqrt δ * ‖J‖) :=
        mul_le_mul_of_nonneg_left hL1_L2 (by positivity)

private lemma picardStep_ball_bounds {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) (B₀ : MagneticEnergySpace b) (L₀ : ℝ)
    (hR_data : (1 + picardInputConst b) * ‖B₀‖ + |L₀| +
      picardInputConst b * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ +
      (∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ≤ R)
    (h4bio : 4 * picardInputConst b * (Classical.choose (exists_diskVelocityCrossL_bound b)) *
      R * Real.sqrt δ ≤ 1)
    {p : PicardState b δ} (hp : p ∈ picardBall b δ R) :
    ‖picardMagCont b inp hδ B₀ p‖ ≤ 2 * R ∧
    ‖reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p))‖ ≤ 2 * R := by
  let c_bio := picardInputConst b
  have hc_bio := picardInputConst_pos b
  let c_v := Classical.choose (exists_diskVelocityCrossL_bound b)
  have hc_v : 0 < c_v := (Classical.choose_spec (exists_diskVelocityCrossL_bound b)).1
  have hbd_v := (Classical.choose_spec (exists_diskVelocityCrossL_bound b)).2
  rw [mem_picardBall_iff] at hp
  have hp1 : ‖p.1‖ ≤ 2 * R := (le_max_left _ _).trans hp
  have hp2 : ‖p.2‖ ≤ 2 * R := (le_max_right _ _).trans hp
  have hu_inf : (eLpNorm (fun t : ℝ ↦ diskVelocityCrossL b (p.2 (Set.projIcc 0 δ hδ.le t))
      (p.1 (Set.projIcc 0 δ hδ.le t))) ∞ (volume.restrict (Ioo 0 δ))).toReal ≤
      4 * c_v * R ^ 2 :=
    (eLpNorm_diskVelocityCross_le b hδ hc_v hbd_v p.1 p.2).trans <|
      (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 hc_v.le)
          (by positivity)).trans_eq
          (by ring)
  have hhom := (picardInputConst_spec b hδ).1 B₀
  have hem := (picardInputConst_spec b hδ).2.2.1 inp.coilCurrent (inp.coilCurrent_locL2 δ hδ)
  have hdisk := (picardInputConst_spec b hδ).2.2.2.1 _
    (memLp_top_diskVelocityCross_comp b hδ p.1 p.2)
    (memLp_diskVelocityCross_comp b hδ p.1 p.2)
  have hdisk' : ‖mqsCont b hδ (forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2))‖ +
      ‖reconstructDiskCurr b (EvolutionSpace.value
        (forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2)))‖ ≤ R := by
    have h1 := hdisk.trans (mul_le_mul_of_nonneg_left hu_inf (by positivity))
    have h2 : c_bio * Real.sqrt δ * (4 * c_v * R ^ 2) =
        (4 * c_bio * c_v * R * Real.sqrt δ) * R := by ring
    rw [h2] at h1
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_right h4bio (by positivity))
  have hM_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ| :=
    intervalIntegral.integral_nonneg (μ := volume) hδ.le fun _ _ ↦ abs_nonneg _
  have hB_le : ‖picardMagCont b inp hδ B₀ p‖ ≤ 2 * R := by
    have htri : ‖picardMagCont b inp hδ B₀ p‖ ≤
        ‖mqsCont b hδ (homogeneousMQSSol b hδ B₀)‖ +
        ‖mqsCont b hδ (forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ))‖ +
        ‖mqsCont b hδ (forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2))‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have h1 : ‖mqsCont b hδ (homogeneousMQSSol b hδ B₀)‖ ≤ (1 + c_bio) * ‖B₀‖ := by
      nlinarith [hhom.1, norm_nonneg B₀]
    have h2 : ‖mqsCont b hδ (forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ))‖ ≤
        c_bio * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ := by
      linarith [norm_nonneg (reconstructDiskCurr b (EvolutionSpace.value
        (forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ))))]
    have h3 : ‖mqsCont b hδ (forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2))‖ ≤
      R := by
      linarith [norm_nonneg (reconstructDiskCurr b (EvolutionSpace.value
        (forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2))))]
    linarith [abs_nonneg L₀]
  have hJ_le : ‖reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p))‖ ≤
    2 * R := by
    have htri := diskCurr_picardMagSol_triangle b inp hδ B₀ p
    have h1 : ‖reconstructDiskCurr b (EvolutionSpace.value (homogeneousMQSSol b hδ B₀))‖ ≤
        (1 + c_bio) * ‖B₀‖ := by
      nlinarith [hhom.2, norm_nonneg B₀]
    have h2 : ‖reconstructDiskCurr b (EvolutionSpace.value
        (forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ)))‖ ≤
        c_bio * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ := by
      linarith [norm_nonneg (mqsCont b hδ (forcedEmMQSSol b hδ (inp.coilCurrent_locL2 δ hδ)))]
    have h3 : ‖reconstructDiskCurr b (EvolutionSpace.value
        (forcedDiskMQSSol b hδ (memLp_diskVelocityCross_comp b hδ p.1 p.2)))‖ ≤ R := by
      linarith [norm_nonneg (mqsCont b hδ (forcedDiskMQSSol b hδ
        (memLp_diskVelocityCross_comp b hδ p.1 p.2)))]
    linarith [abs_nonneg L₀]
  exact ⟨hB_le, hJ_le⟩

private lemma picardStep_mem_ball {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) (B₀ : MagneticEnergySpace b) (L₀ : ℝ)
    (hR_data : (1 + picardInputConst b) * ‖B₀‖ + |L₀| +
      picardInputConst b * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ +
      (∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ≤ R)
    (h4bio : 4 * picardInputConst b * (Classical.choose (exists_diskVelocityCrossL_bound b)) *
      R * Real.sqrt δ ≤ 1)
    (h4T : 4 * (Classical.choose (exists_torqueMap_bound b)) * R * Real.sqrt δ ≤ 1)
    {p : PicardState b δ} (hp : p ∈ picardBall b δ R) :
    picardStep b inp hδ B₀ L₀ p ∈ picardBall b δ R := by
  let c_bio := picardInputConst b
  have hc_bio := picardInputConst_pos b
  let c_T := Classical.choose (exists_torqueMap_bound b)
  have hc_T : 0 < c_T := (Classical.choose_spec (exists_torqueMap_bound b)).1
  have hbd_T := (Classical.choose_spec (exists_torqueMap_bound b)).2
  rw [mem_picardBall_iff]
  obtain ⟨hB_le, hJ_le⟩ := picardStep_ball_bounds b inp hδ hR B₀ L₀ hR_data h4bio hp
  have hL_le : ‖picardAngMom b inp hδ B₀ L₀ p‖ ≤ 2 * R := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    change |L₀ + (∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (picardMagCont b inp hδ B₀ p (Set.projIcc 0 δ hδ.le τ))
          (diskCurrentObsL b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p) τ))) +
      ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ| ≤ 2 * R
    have hTq := intervalIntegral_torque_bound b hδ hc_T hbd_T (picardMagCont b inp hδ B₀ p)
      (reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p))) t
    have hTq_ae : ∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (picardMagCont b inp hδ B₀ p (Set.projIcc 0 δ hδ.le τ))
          (diskCurrentObsL b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p) τ)) =
        ∫ τ in (0 : ℝ)..(t : ℝ),
          torqueMap b (picardMagCont b inp hδ B₀ p (Set.projIcc 0 δ hδ.le τ))
            (reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p)) τ) := by
      rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right t.2.2) le_rfl)
        (reconstructDiskCurr_apply_ae b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p)))]
        with _ hτ
      rw [hτ]
    rw [hTq_ae]
    have hTq_bound : |∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (picardMagCont b inp hδ B₀ p (Set.projIcc 0 δ hδ.le τ))
          (reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p)) τ)| ≤ R := by
      calc _ ≤ c_T * ‖picardMagCont b inp hδ B₀ p‖ *
            (Real.sqrt δ * ‖reconstructDiskCurr b
              (EvolutionSpace.value (picardMagSol b inp hδ B₀ p))‖) := hTq
        _ ≤ c_T * (2 * R) * (Real.sqrt δ * (2 * R)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hB_le hc_T.le)
              (mul_le_mul_of_nonneg_left hJ_le (Real.sqrt_nonneg _))
              (by positivity) (by positivity)
        _ = (4 * c_T * R * Real.sqrt δ) * R := by ring
        _ ≤ 1 * R := mul_le_mul_of_nonneg_right h4T (by positivity)
        _ = R := one_mul R
    have hExt_bound : |∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ| ≤
        ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ| := by
      refine (intervalIntegral.abs_integral_le_integral_abs t.2.1).trans ?_
      rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le hδ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set (inp.externalTorque_locL1 δ hδ).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo_right t.2.2))
    have htri : |L₀ + (∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (picardMagCont b inp hδ B₀ p (Set.projIcc 0 δ hδ.le τ))
          (reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p)) τ)) +
        ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ| ≤
        |L₀| + |∫ τ in (0 : ℝ)..(t : ℝ),
          torqueMap b (picardMagCont b inp hδ B₀ p (Set.projIcc 0 δ hδ.le τ))
            (reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p)) τ)| +
        |∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have hcb : 0 ≤ c_bio * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ := by positivity
    have hB0 : 0 ≤ (1 + c_bio) * ‖B₀‖ := by positivity
    linarith
  exact max_le hB_le hL_le

private lemma torqueMap_sub_sub {m : ℕ} (b : EddyCurrentBrake m)
    (B₁ B₂ : MagneticEnergySpace b) (J₁ J₂ : L2On b.geom.disk) :
    torqueMap b B₁ J₁ - torqueMap b B₂ J₂ =
      torqueMap b (B₁ - B₂) J₁ + torqueMap b B₂ (J₁ - J₂) := by
  have h1 : torqueMap b (B₁ - B₂) = torqueMap b B₁ - torqueMap b B₂ :=
    (torqueMap b).map_sub B₁ B₂
  have h2 : torqueMap b B₂ (J₁ - J₂) = torqueMap b B₂ J₁ - torqueMap b B₂ J₂ :=
    (torqueMap b B₂).map_sub J₁ J₂
  rw [h1, sub_apply, h2]
  abel

private lemma integral_torqueMap_sub_split {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (B₁ B₂ : C(Icc 0 δ, MagneticEnergySpace b))
    (J₁ J₂ : Lp (L2On b.geom.disk) 2 (volume.restrict (Ioo 0 δ))) (t : Icc 0 δ) :
    ∫ τ in (0 : ℝ)..(t : ℝ),
        (torqueMap b (B₁ (Set.projIcc 0 δ hδ.le τ)) (J₁ τ) -
          torqueMap b (B₂ (Set.projIcc 0 δ hδ.le τ)) (J₂ τ)) =
      (∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b ((B₁ - B₂) (Set.projIcc 0 δ hδ.le τ)) (J₁ τ)) +
      ∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (B₂ (Set.projIcc 0 δ hδ.le τ)) ((J₁ - J₂) τ) := by
  have hi1 : IntervalIntegrable
      (fun τ ↦ torqueMap b ((B₁ - B₂) (Set.projIcc 0 δ hδ.le τ)) (J₁ τ)) volume 0 t.1 :=
    intervalIntegrable_Ioo_mono (integrableOn_torqueMap_lp b hδ (B₁ - B₂) J₁) le_rfl t.2.1 t.2.2
  have hi2 : IntervalIntegrable
      (fun τ ↦ torqueMap b (B₂ (Set.projIcc 0 δ hδ.le τ)) ((J₁ - J₂) τ)) volume 0 t.1 :=
    intervalIntegrable_Ioo_mono (integrableOn_torqueMap_lp b hδ B₂ (J₁ - J₂)) le_rfl t.2.1 t.2.2
  have hsub : ∀ᵐ τ ∂volume, τ ∈ Ioo 0 δ → (J₁ - J₂) τ = J₁ τ - J₂ τ :=
    (ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_sub J₁ J₂)
  refine (intervalIntegral.integral_congr_ae ?_).trans (intervalIntegral.integral_add hi1 hi2)
  filter_upwards [hsub, (by rw [ae_iff]; simp : ∀ᵐ τ ∂volume, τ ≠ t.1)] with τ hτ hne hIoc
  rw [uIoc_of_le t.2.1] at hIoc
  have hτIoo : τ ∈ Ioo 0 δ := ⟨hIoc.1, (lt_of_le_of_ne hIoc.2 hne).trans_le t.2.2⟩
  rw [hτ hτIoo, ContinuousMap.sub_apply]
  exact torqueMap_sub_sub b (B₁ (Set.projIcc 0 δ hδ.le τ))
    (B₂ (Set.projIcc 0 δ hδ.le τ)) (J₁ τ) (J₂ τ)

private lemma integral_torqueMap_eq_reconstruct {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ}
    (hδ : 0 < δ) (B : C(Icc 0 δ, MagneticEnergySpace b))
    (v : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ))) (t : Icc 0 δ) :
    ∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (B (Set.projIcc 0 δ hδ.le τ)) (diskCurrentObsL b (v τ)) =
      ∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (B (Set.projIcc 0 δ hδ.le τ)) (reconstructDiskCurr b v τ) := by
  have hae : ∀ᵐ τ ∂volume, τ ∈ Ioo 0 δ → reconstructDiskCurr b v τ = diskCurrentObsL b (v τ) :=
    (ae_restrict_iff' measurableSet_Ioo).mp (reconstructDiskCurr_apply_ae b v)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae, (by rw [ae_iff]; simp : ∀ᵐ τ ∂volume, τ ≠ t.1)] with τ hτ hne hIoc
  rw [uIoc_of_le t.2.1] at hIoc
  rw [hτ ⟨hIoc.1, (lt_of_le_of_ne hIoc.2 hne).trans_le t.2.2⟩]

private lemma picardAngMom_sub_apply {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (B₀ : MagneticEnergySpace b) (L₀ : ℝ) (p₁ p₂ : PicardState b δ)
    (t : Icc 0 δ) :
    (picardAngMom b inp hδ B₀ L₀ p₁ - picardAngMom b inp hδ B₀ L₀ p₂) t =
      (∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b ((picardMagCont b inp hδ B₀ p₁ - picardMagCont b inp hδ B₀ p₂)
          (Set.projIcc 0 δ hδ.le τ))
          (reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₁)) τ)) +
      ∫ τ in (0 : ℝ)..(t : ℝ),
        torqueMap b (picardMagCont b inp hδ B₀ p₂ (Set.projIcc 0 δ hδ.le τ))
          ((reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₁)) -
            reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₂))) τ) := by
  let B₁ := picardMagCont b inp hδ B₀ p₁
  let B₂ := picardMagCont b inp hδ B₀ p₂
  let J₁ := reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₁))
  let J₂ := reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₂))
  let I₁ := ∫ τ in (0 : ℝ)..(t : ℝ), torqueMap b (B₁ (Set.projIcc 0 δ hδ.le τ)) (J₁ τ)
  let I₂ := ∫ τ in (0 : ℝ)..(t : ℝ), torqueMap b (B₂ (Set.projIcc 0 δ hδ.le τ)) (J₂ τ)
  let Iext := ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ
  have h_ae1 := integral_torqueMap_eq_reconstruct b hδ B₁
    (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₁)) t
  have h_ae2 := integral_torqueMap_eq_reconstruct b hδ B₂
    (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₂)) t
  have hp1 : picardAngMom b inp hδ B₀ L₀ p₁ t = L₀ + I₁ + Iext := by
    rw [picardAngMom_apply]; exact congrArg (fun x ↦ L₀ + x + Iext) h_ae1
  have hp2 : picardAngMom b inp hδ B₀ L₀ p₂ t = L₀ + I₂ + Iext := by
    rw [picardAngMom_apply]; exact congrArg (fun x ↦ L₀ + x + Iext) h_ae2
  have hdiff : I₁ - I₂ =
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (torqueMap b (B₁ (Set.projIcc 0 δ hδ.le τ)) (J₁ τ) -
          torqueMap b (B₂ (Set.projIcc 0 δ hδ.le τ)) (J₂ τ)) :=
    (intervalIntegral.integral_sub
      (intervalIntegrable_Ioo_mono (integrableOn_torqueMap_lp b hδ B₁ J₁) le_rfl t.2.1 t.2.2)
      (intervalIntegrable_Ioo_mono (integrableOn_torqueMap_lp b hδ B₂ J₂)
        le_rfl t.2.1 t.2.2)).symm
  calc (picardAngMom b inp hδ B₀ L₀ p₁ - picardAngMom b inp hδ B₀ L₀ p₂) t
      = picardAngMom b inp hδ B₀ L₀ p₁ t - picardAngMom b inp hδ B₀ L₀ p₂ t := rfl
    _ = (L₀ + I₁ + Iext) - (L₀ + I₂ + Iext) := by rw [hp1, hp2]
    _ = I₁ - I₂ := by ring
    _ = _ := hdiff.trans (integral_torqueMap_sub_split b hδ B₁ B₂ J₁ J₂ t)

private lemma picardStep_lipschitz {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) (B₀ : MagneticEnergySpace b) (L₀ : ℝ)
    (hR_data : (1 + picardInputConst b) * ‖B₀‖ + |L₀| +
      picardInputConst b * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ +
      (∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ≤ R)
    (h4bio_half : 4 * picardInputConst b * (Classical.choose (exists_diskVelocityCrossL_bound b)) *
      R * Real.sqrt δ ≤ 1 / 2)
    (h16 : 16 * (Classical.choose (exists_torqueMap_bound b)) * picardInputConst b *
      (Classical.choose (exists_diskVelocityCrossL_bound b)) * R ^ 2 * δ ≤ 1 / 2)
    {p₁ p₂ : PicardState b δ} (hp₁ : p₁ ∈ picardBall b δ R) (hp₂ : p₂ ∈ picardBall b δ R) :
    dist (picardStep b inp hδ B₀ L₀ p₁) (picardStep b inp hδ B₀ L₀ p₂) ≤
      (1 / 2 : ℝ) * dist p₁ p₂ := by
  let c_bio := picardInputConst b
  have hc_bio := picardInputConst_pos b
  let c_v := Classical.choose (exists_diskVelocityCrossL_bound b)
  have hc_v : 0 < c_v := (Classical.choose_spec (exists_diskVelocityCrossL_bound b)).1
  have hbd_v := (Classical.choose_spec (exists_diskVelocityCrossL_bound b)).2
  let c_T := Classical.choose (exists_torqueMap_bound b)
  have hc_T : 0 < c_T := (Classical.choose_spec (exists_torqueMap_bound b)).1
  have hbd_T := (Classical.choose_spec (exists_torqueMap_bound b)).2
  have h4bio : 4 * c_bio * c_v * R * Real.sqrt δ ≤ 1 := by linarith
  obtain ⟨hB₁_le, hJ₁_le⟩ := picardStep_ball_bounds b inp hδ hR B₀ L₀ hR_data h4bio hp₁
  obtain ⟨hB₂_le, _⟩ := picardStep_ball_bounds b inp hδ hR B₀ L₀ hR_data h4bio hp₂
  rw [mem_picardBall_iff] at hp₁ hp₂
  have hp1_norm : ‖p₁.1‖ ≤ 2 * R := (le_max_left _ _).trans hp₁
  have hp2_norm : ‖p₂.2‖ ≤ 2 * R := (le_max_right _ _).trans hp₂
  let u₁ := memLp_diskVelocityCross_comp b hδ p₁.1 p₁.2
  let u₂ := memLp_diskVelocityCross_comp b hδ p₂.1 p₂.2
  have hB_diff_eq : picardMagCont b inp hδ B₀ p₁ - picardMagCont b inp hδ B₀ p₂ =
      mqsCont b hδ (forcedDiskMQSSol b hδ (u₁.sub u₂)) :=
    picardMagCont_sub b inp hδ B₀ p₁ p₂
  have hbio_diff := (picardInputConst_spec b hδ).2.2.2.1 _
    ((memLp_top_diskVelocityCross_comp b hδ p₁.1 p₁.2).sub
      (memLp_top_diskVelocityCross_comp b hδ p₂.1 p₂.2)) (u₁.sub u₂)
  have hsum_le : c_v * (‖p₁.1‖ + ‖p₂.2‖) ≤ 4 * c_v * R := by nlinarith
  have hu_diff : (eLpNorm ((fun t : ℝ ↦ diskVelocityCrossL b (p₁.2 (Set.projIcc 0 δ hδ.le t))
      (p₁.1 (Set.projIcc 0 δ hδ.le t))) -
    (fun t : ℝ ↦ diskVelocityCrossL b (p₂.2 (Set.projIcc 0 δ hδ.le t))
      (p₂.1 (Set.projIcc 0 δ hδ.le t)))) ∞ (volume.restrict (Ioo 0 δ))).toReal ≤
      4 * c_v * R * dist p₁ p₂ :=
    (eLpNorm_diskVelocityCross_sub_le b hδ hc_v hbd_v p₁ p₂).trans <|
      (mul_le_mul_of_nonneg_right hsum_le dist_nonneg).trans_eq (by ring)
  have hBJ_diff : ‖picardMagCont b inp hδ B₀ p₁ - picardMagCont b inp hδ B₀ p₂‖ +
      ‖reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₁)) -
        reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₂))‖ ≤
      (4 * c_bio * c_v * R * Real.sqrt δ) * dist p₁ p₂ := by
    rw [hB_diff_eq, diskCurr_picardMagSol_sub]
    exact hbio_diff.trans <|
      (mul_le_mul_of_nonneg_left hu_diff (by positivity)).trans_eq (by ring)
  have hB_diff_raw : ‖picardMagCont b inp hδ B₀ p₁ - picardMagCont b inp hδ B₀ p₂‖ ≤
      (4 * c_bio * c_v * R * Real.sqrt δ) * dist p₁ p₂ := by
    let J₁ := reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₁))
    let J₂ := reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₂))
    linarith [norm_nonneg (J₁ - J₂)]
  have hB_diff : ‖picardMagCont b inp hδ B₀ p₁ - picardMagCont b inp hδ B₀ p₂‖ ≤
      (1 / 2 : ℝ) * dist p₁ p₂ :=
    hB_diff_raw.trans (mul_le_mul_of_nonneg_right h4bio_half dist_nonneg)
  have hJ_diff : ‖reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₁)) -
      reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₂))‖ ≤
      (4 * c_bio * c_v * R * Real.sqrt δ) * dist p₁ p₂ := by
    linarith [norm_nonneg (picardMagCont b inp hδ B₀ p₁ - picardMagCont b inp hδ B₀ p₂)]
  have hL_diff : ‖picardAngMom b inp hδ B₀ L₀ p₁ - picardAngMom b inp hδ B₀ L₀ p₂‖ ≤
      (1 / 2 : ℝ) * dist p₁ p₂ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    let B₁ := picardMagCont b inp hδ B₀ p₁
    let B₂ := picardMagCont b inp hδ B₀ p₂
    let J₁ := reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₁))
    let J₂ := reconstructDiskCurr b (EvolutionSpace.value (picardMagSol b inp hδ B₀ p₂))
    rw [picardAngMom_sub_apply]
    have hterm1 := (intervalIntegral_torque_bound b hδ hc_T hbd_T (B₁ - B₂) J₁ t).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left hB_diff_raw hc_T.le)
        (mul_le_mul_of_nonneg_left hJ₁_le (Real.sqrt_nonneg _))
        (by positivity) (by positivity)).trans_eq <| by
          calc c_T * ((4 * c_bio * c_v * R * Real.sqrt δ) * dist p₁ p₂) * (Real.sqrt δ * (2 * R))
              = 8 * c_T * c_bio * c_v * R ^ 2 * (Real.sqrt δ * Real.sqrt δ) * dist p₁ p₂ := by ring
            _ = 8 * c_T * c_bio * c_v * R ^ 2 * δ * dist p₁ p₂ := by
                rw [Real.mul_self_sqrt hδ.le]
    have hterm2 := (intervalIntegral_torque_bound b hδ hc_T hbd_T B₂ (J₁ - J₂) t).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left hB₂_le hc_T.le)
        (mul_le_mul_of_nonneg_left hJ_diff (Real.sqrt_nonneg _))
        (by positivity) (by positivity)).trans_eq <| by
          calc c_T * (2 * R) * (Real.sqrt δ * ((4 * c_bio * c_v * R * Real.sqrt δ) * dist p₁ p₂))
              = 8 * c_T * c_bio * c_v * R ^ 2 * (Real.sqrt δ * Real.sqrt δ) * dist p₁ p₂ := by ring
            _ = 8 * c_T * c_bio * c_v * R ^ 2 * δ * dist p₁ p₂ := by
                rw [Real.mul_self_sqrt hδ.le]
    exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans
      (by linarith [mul_le_mul_of_nonneg_right h16 (dist_nonneg (x := p₁) (y := p₂))]))
  have hdist : dist (picardStep b inp hδ B₀ L₀ p₁) (picardStep b inp hδ B₀ L₀ p₂) =
      max ‖picardMagCont b inp hδ B₀ p₁ - picardMagCont b inp hδ B₀ p₂‖
        ‖picardAngMom b inp hδ B₀ L₀ p₁ - picardAngMom b inp hδ B₀ L₀ p₂‖ :=
    dist_eq_norm _ _
  rw [hdist]
  exact max_le hB_diff hL_diff

/-- Explicit uniform Picard contraction and fixed-point existence: for any $R \ge 1$, there exists
$\delta_0 > 0$ depending only on $(b, R)$ such that whenever $0 < \delta \le \delta_0$ and the
initial data and inputs satisfy $(1 + c_{\mathrm{bio}})\|B_0\|_{X_B} + |L_0| +
c_{\mathrm{bio}}\|i\|_{L^2(0, \delta)} + \int_0^\delta |M_{\mathrm{ext}}| \le R$, there exists a
`CoupledVoCSolution` on $[0, \delta]$ in $\mathcal S_{\delta, R}$, and `picardStep` is a
$1/2$-contraction on $\mathcal S_{\delta, R}$. -/
theorem exists_picard_contraction_params {m : ℕ} (b : EddyCurrentBrake m) (R : ℝ) (hR : 1 ≤ R) :
    ∃ δ₀ > 0, ∀ (inp : BrakeInputs m) {δ : ℝ} (hδ : 0 < δ), δ ≤ δ₀ →
      ∀ (B₀ : MagneticEnergySpace b) (L₀ : ℝ),
      (1 + picardInputConst b) * ‖B₀‖ + |L₀| +
        picardInputConst b * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ +
        (∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ≤ R →
      (∃ sol : CoupledVoCSolution b inp hδ B₀ L₀,
        (sol.magCont, sol.angMom) ∈ picardBall b δ R) ∧
      (∀ p₁ p₂ : PicardState b δ, p₁ ∈ picardBall b δ R → p₂ ∈ picardBall b δ R →
        dist (picardStep b inp hδ B₀ L₀ p₁) (picardStep b inp hδ B₀ L₀ p₂) ≤
          (1 / 2 : ℝ) * dist p₁ p₂) := by
  let c_bio := picardInputConst b
  have hc_bio := picardInputConst_pos b
  let c_v := Classical.choose (exists_diskVelocityCrossL_bound b)
  have hc_v : 0 < c_v := (Classical.choose_spec (exists_diskVelocityCrossL_bound b)).1
  let c_T := Classical.choose (exists_torqueMap_bound b)
  have hc_T : 0 < c_T := (Classical.choose_spec (exists_torqueMap_bound b)).1
  let M : ℝ := 1 + 4 * c_bio * c_v * R + 4 * c_T * R + 32 * c_T * c_bio * c_v * R ^ 2
  have hM : 1 ≤ M := by
    dsimp only [M]
    have : 0 ≤ 4 * c_bio * c_v * R + 4 * c_T * R + 32 * c_T * c_bio * c_v * R ^ 2 := by positivity
    linarith
  let η : ℝ := 1 / (2 * M)
  have hη : 0 < η := by positivity
  refine ⟨min 1 (η ^ 2), by positivity, fun inp {δ} hδ hδ₀ B₀ L₀ hR_data ↦ ?_⟩
  have hδ_le_one : δ ≤ 1 := hδ₀.trans (min_le_left _ _)
  have hsqrt_le_η : Real.sqrt δ ≤ η :=
    (Real.sqrt_le_sqrt (hδ₀.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq hη.le)
  have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
    calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.le).symm
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt (by nlinarith)
  have hM_eta : M * η = 1 / 2 := by dsimp only [η]; field_simp
  have h4bio_half : 4 * c_bio * c_v * R * Real.sqrt δ ≤ 1 / 2 := by
    have h1 : 4 * c_bio * c_v * R * Real.sqrt δ ≤ 4 * c_bio * c_v * R * η :=
      mul_le_mul_of_nonneg_left hsqrt_le_η (by positivity)
    have h2 : 4 * c_bio * c_v * R * η ≤ M * η := by
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      dsimp only [M]
      have : 0 ≤ 1 + 4 * c_T * R + 32 * c_T * c_bio * c_v * R ^ 2 := by positivity
      linarith
    linarith
  have h4bio : 4 * c_bio * c_v * R * Real.sqrt δ ≤ 1 := by linarith
  have h4T : 4 * c_T * R * Real.sqrt δ ≤ 1 := by
    have h1 : 4 * c_T * R * Real.sqrt δ ≤ 4 * c_T * R * η :=
      mul_le_mul_of_nonneg_left hsqrt_le_η (by positivity)
    have h2 : 4 * c_T * R * η ≤ M * η := by
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      dsimp only [M]
      have : 0 ≤ 1 + 4 * c_bio * c_v * R + 32 * c_T * c_bio * c_v * R ^ 2 := by positivity
      linarith
    linarith
  have h16 : 16 * c_T * c_bio * c_v * R ^ 2 * δ ≤ 1 / 2 := by
    have h1 : 16 * c_T * c_bio * c_v * R ^ 2 * δ ≤ 16 * c_T * c_bio * c_v * R ^ 2 * η :=
      mul_le_mul_of_nonneg_left (hδ_le_sqrt.trans hsqrt_le_η) (by positivity)
    have h2 : 16 * c_T * c_bio * c_v * R ^ 2 * η ≤ M * η := by
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      dsimp only [M]
      have : 0 ≤ 1 + 4 * c_bio * c_v * R + 4 * c_T * R + 16 * c_T * c_bio * c_v * R ^ 2 := by
        positivity
      linarith
    linarith
  have hmaps : ∀ p ∈ picardBall b δ R, picardStep b inp hδ B₀ L₀ p ∈ picardBall b δ R :=
    fun _ hp ↦ picardStep_mem_ball b inp hδ hR B₀ L₀ hR_data h4bio h4T hp
  have hcontr : ∀ (p₁ p₂ : PicardState b δ), p₁ ∈ picardBall b δ R → p₂ ∈ picardBall b δ R →
      dist (picardStep b inp hδ B₀ L₀ p₁) (picardStep b inp hδ B₀ L₀ p₂) ≤
        (1 / 2 : ℝ) * dist p₁ p₂ :=
    fun _ _ hp₁ hp₂ ↦ picardStep_lipschitz b inp hδ hR B₀ L₀ hR_data h4bio_half h16 hp₁ hp₂
  refine ⟨?_, hcontr⟩
  have : CompleteSpace (picardBall b δ R) := Metric.isClosed_closedBall.completeSpace_coe
  let p₀ : picardBall b δ R := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  let Fsub : picardBall b δ R → picardBall b δ R :=
    fun p ↦ ⟨picardStep b inp hδ B₀ L₀ p.1, hmaps p.1 p.2⟩
  have hF_contr : ContractingWith ⟨1 / 2, by norm_num⟩ Fsub :=
    ⟨by change (1 / 2 : ℝ) < 1; norm_num,
      LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ hcontr p₁.1 p₂.1 p₁.2 p₂.2⟩
  obtain ⟨p_star, hp_fix, _⟩ := hF_contr.exists_fixedPoint p₀ (edist_ne_top p₀ (Fsub p₀))
  have hp_eq : picardStep b inp hδ B₀ L₀ p_star.1 = p_star.1 := congrArg Subtype.val hp_fix
  exact ⟨coupledVoCSolution_of_picardFixed b inp hδ B₀ L₀ hp_eq, p_star.2⟩

/-- Local existence of a `CoupledVoCSolution` on $[0, \delta]$ for arbitrary initial data
$(B_0, L_0) \in X_B \times \mathbb{R}$ and inputs $(i, M_{\mathrm{ext}})$. -/
theorem exists_local_voc_solution {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    (B₀ : MagneticEnergySpace b) (L₀ : ℝ) :
    ∃ (δ : ℝ) (hδ : 0 < δ), Nonempty (CoupledVoCSolution b inp hδ B₀ L₀) := by
  let c_bio := picardInputConst b
  have hM1_int : IntegrableOn (fun τ ↦ |inp.externalTorque τ|) (Ioo 0 1) volume :=
    (inp.externalTorque_locL1 1 zero_lt_one).abs
  let R : ℝ := 1 + (1 + c_bio) * ‖B₀‖ + |L₀| +
    c_bio * ‖(inp.coilCurrent_locL2 1 zero_lt_one).toLp inp.coilCurrent‖ +
    ∫ τ in (0 : ℝ)..1, |inp.externalTorque τ|
  have hR : 1 ≤ R := by
    dsimp only [R]
    have h1 := picardInputConst_pos b
    have h2 : 0 ≤ ∫ τ in (0 : ℝ)..1, |inp.externalTorque τ| :=
      intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun _ _ ↦ abs_nonneg _
    have : 0 ≤ (1 + c_bio) * ‖B₀‖ + |L₀| +
        c_bio * ‖(inp.coilCurrent_locL2 1 zero_lt_one).toLp inp.coilCurrent‖ := by positivity
    linarith
  obtain ⟨δ₀, hδ₀, hpic⟩ := exists_picard_contraction_params b R hR
  let δ := min 1 δ₀
  have hδ : 0 < δ := lt_min zero_lt_one hδ₀
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hi_le : ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ ≤
      ‖(inp.coilCurrent_locL2 1 zero_lt_one).toLp inp.coilCurrent‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [memLp_toLp_norm_sq_eq_integral, memLp_toLp_norm_sq_eq_integral]
    have hi1 := inp.coilCurrent_locL2 1 zero_lt_one
    exact setIntegral_mono_set
      ((memLp_two_iff_integrable_sq_norm hi1.aestronglyMeasurable).mp hi1)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_right hδ1))
  have hM_le : ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ| ≤
      ∫ τ in (0 : ℝ)..1, |inp.externalTorque τ| := by
    rw [intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hM1_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_right hδ1))
  have hR_data : (1 + picardInputConst b) * ‖B₀‖ + |L₀| +
      picardInputConst b * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ +
      (∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ≤ R := by
    have := picardInputConst_pos b
    dsimp only [R]
    nlinarith
  obtain ⟨⟨sol, _⟩, _⟩ := hpic inp hδ (min_le_right _ _) B₀ L₀ hR_data
  exact ⟨δ, hδ, ⟨sol⟩⟩

/-- Uniform-timestep local continuation (`paper_weak.tex`, lines 3022–3036): for every
$T_* > 0$ and $R_* > 0$, there exists $\delta_* > 0$ depending only on $(b, i, M_{\mathrm{ext}},
T_*, R_*)$ such that from every $t_0 \in [0, T_*]$ and every state $(B_1, L_1)$ with
$\|B_1\|_{X_B} + |L_1| \le R_*$, the shifted system admits a `CoupledVoCSolution` on
$[0, \delta_*]$. -/
theorem exists_uniform_local_voc_solution {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    (T_star R_star : ℝ) (hT_star : 0 < T_star) (hR_star : 0 < R_star) :
    ∃ (δ_star : ℝ) (hδ_star : 0 < δ_star), ∀ {t₀ : ℝ} (ht₀ : 0 ≤ t₀), t₀ ≤ T_star →
      ∀ (B₁ : MagneticEnergySpace b) (L₁ : ℝ), ‖B₁‖ + |L₁| ≤ R_star →
      Nonempty (CoupledVoCSolution b (inp.shift t₀ ht₀) hδ_star B₁ L₁) := by
  let c_bio := picardInputConst b
  have hc_bio := picardInputConst_pos b
  let R : ℝ := 3 + (1 + c_bio) * R_star
  have hR : 1 ≤ R := by
    dsimp only [R]
    have : 0 ≤ (1 + c_bio) * R_star := by positivity
    linarith
  obtain ⟨δ₀, hδ₀, hpic⟩ := exists_picard_contraction_params b R hR
  have hT1 : 0 < T_star + 1 := by linarith
  have hi_int : IntegrableOn (fun τ ↦ ‖inp.coilCurrent τ‖ ^ 2) (Ioo 0 (T_star + 1)) volume :=
    (memLp_two_iff_integrable_sq_norm (inp.coilCurrent_locL2 (T_star +
      1) hT1).aestronglyMeasurable).mp
      (inp.coilCurrent_locL2 (T_star + 1) hT1)
  have hM_int : IntegrableOn (fun τ ↦ |inp.externalTorque τ|) (Ioo 0 (T_star + 1)) volume :=
    (inp.externalTorque_locL1 (T_star + 1) hT1).abs
  let Fi : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, ‖inp.coilCurrent τ‖ ^ 2
  let FM : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, |inp.externalTorque τ|
  have hFi_uc : UniformContinuousOn Fi (Icc 0 (T_star + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (continuousOn_iff_continuous_domRestrict.mpr
        (continuous_primitive_of_integrableOn_Ioo hi_int))
  have hFM_uc : UniformContinuousOn FM (Icc 0 (T_star + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (continuousOn_iff_continuous_domRestrict.mpr
        (continuous_primitive_of_integrableOn_Ioo hM_int))
  have hεi : 0 < (1 / c_bio) ^ 2 := by positivity
  obtain ⟨ηi, hηi, hηi_spec⟩ := Metric.uniformContinuousOn_iff.mp hFi_uc ((1 / c_bio) ^ 2) hεi
  obtain ⟨ηM, hηM, hηM_spec⟩ := Metric.uniformContinuousOn_iff.mp hFM_uc 1 zero_lt_one
  let δ_star : ℝ := min (min 1 δ₀) (min (ηi / 2) (ηM / 2))
  have hδ_star : 0 < δ_star := by positivity
  refine ⟨δ_star, hδ_star, fun {t₀} ht₀ ht₀T B₁ L₁ hB₁L₁ ↦ ?_⟩
  have hδ_le_one : δ_star ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_δ₀ : δ_star ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_ηi : δ_star < ηi :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδ_lt_ηM : δ_star < ηM :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have ht₀_mem : t₀ ∈ Icc 0 (T_star + 1) := ⟨ht₀, by linarith⟩
  have ht₀δ_mem : t₀ + δ_star ∈ Icc 0 (T_star + 1) := ⟨by linarith, by linarith⟩
  have hdist_eq : dist (t₀ + δ_star) t₀ = δ_star := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_star]
  have hi_shift : c_bio * ‖((inp.shift t₀ ht₀).coilCurrent_locL2 δ_star hδ_star).toLp
      (inp.shift t₀ ht₀).coilCurrent‖ ≤ 1 := by
    refine (le_div_iff₀' hc_bio).mp ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [memLp_toLp_norm_sq_eq_integral, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hδ_star.le]
    have hcomp : ∫ r in (0 : ℝ)..δ_star, ‖(inp.shift t₀ ht₀).coilCurrent r‖ ^ 2 =
        Fi (t₀ + δ_star) - Fi t₀ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀).mpr
          (hi_int.mono_set (Ioo_subset_Ioo_right (by linarith))))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : t₀ ≤ t₀ + δ_star)).mpr
          (hi_int.mono_set (Ioo_subset_Ioo ht₀ (by linarith))))
      have hshift := intervalIntegral.integral_comp_add_left
        (fun τ ↦ ‖inp.coilCurrent τ‖ ^ 2) t₀ (a := 0) (b := δ_star)
      rw [add_zero] at hshift
      simp only [Fi, BrakeInputs.shift_coilCurrent]
      linarith
    rw [hcomp]
    exact (le_abs_self _).trans (le_of_lt <| by
      have h := hηi_spec (t₀ + δ_star) ht₀δ_mem t₀ ht₀_mem (by rw [hdist_eq]; exact hδ_lt_ηi)
      rwa [Real.dist_eq] at h)
  have hM_shift : ∫ r in (0 : ℝ)..δ_star, |(inp.shift t₀ ht₀).externalTorque r| ≤ 1 := by
    have hcomp : ∫ r in (0 : ℝ)..δ_star, |(inp.shift t₀ ht₀).externalTorque r| =
        FM (t₀ + δ_star) - FM t₀ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀).mpr
          (hM_int.mono_set (Ioo_subset_Ioo_right (by linarith))))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : t₀ ≤ t₀ + δ_star)).mpr
          (hM_int.mono_set (Ioo_subset_Ioo ht₀ (by linarith))))
      have hshift := intervalIntegral.integral_comp_add_left
        (fun τ ↦ |inp.externalTorque τ|) t₀ (a := 0) (b := δ_star)
      rw [add_zero] at hshift
      simp only [FM, BrakeInputs.shift_externalTorque]
      linarith
    rw [hcomp]
    exact (le_abs_self _).trans (le_of_lt <| by
      have h := hηM_spec (t₀ + δ_star) ht₀δ_mem t₀ ht₀_mem (by rw [hdist_eq]; exact hδ_lt_ηM)
      rwa [Real.dist_eq] at h)
  have hB₁_bound : (1 + picardInputConst b) * ‖B₁‖ + |L₁| ≤ (1 + c_bio) * R_star := by
    have h1 : ‖B₁‖ + |L₁| ≤ R_star := hB₁L₁
    have h2 : (1 + c_bio) * ‖B₁‖ + |L₁| ≤ (1 + c_bio) * (‖B₁‖ + |L₁|) := by
      nlinarith [abs_nonneg L₁]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + c_bio by positivity)]
  have hR_data : (1 + picardInputConst b) * ‖B₁‖ + |L₁| +
      picardInputConst b * ‖((inp.shift t₀ ht₀).coilCurrent_locL2 δ_star hδ_star).toLp
        (inp.shift t₀ ht₀).coilCurrent‖ +
      (∫ r in (0 : ℝ)..δ_star, |(inp.shift t₀ ht₀).externalTorque r|) ≤ R := by
    dsimp only [R]
    linarith
  obtain ⟨⟨sol, _⟩, _⟩ := hpic (inp.shift t₀ ht₀) hδ_star hδ_le_δ₀ B₁ L₁ hR_data
  exact ⟨sol⟩

end PicardContraction

end Papers.arxiv_2608_05606
end
