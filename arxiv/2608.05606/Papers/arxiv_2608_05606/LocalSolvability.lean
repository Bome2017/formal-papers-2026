module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606 (v1), https://arxiv.org/abs/2608.05606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05606.LocalPicard
public import Papers.arxiv_2608_05606.VoCConcat

import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.LiminfLimsup
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Local Uniqueness, Maximal Solutions, and Blow-Up Alternative

Formalizes Proposition `prop:local_solvability_integral_system`
(`paper_weak.tex`, lines 2683–3048): time-translation (`tail`) of
variation-of-constants solutions, local and interval uniqueness (`coupledVoCSolution_unique`),
maximal existence time $t_{\max} \in (0, \infty]$ (`MaximalVoCSolution`), and the blow-up
alternative $\limsup_{t \nearrow t_{\max}} (\|\bm B(t)\|_{X_B} + |L(t)|) = \infty$ when
$t_{\max} < \infty$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Source
discrepancies:
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_05606

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti (EvolutionSpace)
open TauCeti.Semigroups (StronglyContinuousSemigroup ContractionSemigroup)
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal Topology

private abbrev coupledForcing {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m) {δ : ℝ}
    (hδ : 0 < δ) (B : C(Icc 0 δ, MagneticEnergySpace b)) (L : C(Icc 0 δ, ℝ)) (τ : ℝ) :
    StrongDual ℝ (FiniteDissipationSpace b) :=
  emInputL b (inp.coilCurrent τ) + diskInputL b
    (diskVelocityCrossL b (L (Set.projIcc 0 δ hδ.le τ)) (B (Set.projIcc 0 δ hδ.le τ)))

private abbrev torqueIntegrand {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (B : C(Icc 0 δ, MagneticEnergySpace b))
    (v : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ))) (τ : ℝ) : ℝ :=
  torqueMap b (B (Set.projIcc 0 δ hδ.le τ)) (diskCurrentObsL b (v τ))

private lemma intervalIntegrable_Ioo_mono {f : ℝ → ℝ} {a b c d : ℝ} (h : IntegrableOn f (Ioo a b))
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr (h.mono_set (Ioo_subset_Ioo hac hdb))

private lemma memLp_coupled_forcing {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (magCont : C(Icc 0 δ, MagneticEnergySpace b)) (angMom : C(Icc 0 δ, ℝ)) :
    MemLp (coupledForcing b inp hδ magCont angMom) 2 (volume.restrict (Ioo 0 δ)) :=
  ((emInputL b).comp_memLp' (inp.coilCurrent_locL2 δ hδ)).add
    ((diskInputL b).comp_memLp'
      ((Continuous.continuousOn
        (((diskVelocityCrossL b).continuous.comp
          (angMom.continuous.comp continuous_projIcc)).clm_apply
          (magCont.continuous.comp continuous_projIcc)) |>.memLp_top_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top))

private lemma integrableOn_torque_comp {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (magVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ)))
    (magCont : C(Icc 0 δ, MagneticEnergySpace b)) :
    IntegrableOn (torqueIntegrand b hδ magCont magVal) (Ioo 0 δ) volume := by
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

private lemma mqs_gelfand_comm {m : ℕ} (b : EddyCurrentBrake m) (s : ℝ)
    (x : MagneticEnergySpace b) :
    FiniteDissipationSpace.gelfandEmbedL b
        ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator s x) =
      (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator s
        (FiniteDissipationSpace.gelfandEmbedL b x) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    mqsExtrapolatedSemigroup_gelfandEmbedL]

private lemma measurePreserving_add_Ioo (t₀ δ : ℝ) :
    MeasurePreserving (fun r : ℝ ↦ t₀ + r) (volume.restrict (Ioo 0 δ))
      (volume.restrict (Ioo t₀ (t₀ + δ))) := by
  have hpre : (fun r : ℝ ↦ t₀ + r) ⁻¹' Ioo t₀ (t₀ + δ) = Ioo 0 δ := by
    ext r; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simpa only [hpre] using (measurePreserving_add_left (volume : Measure ℝ) t₀).restrict_preimage
    (s := Ioo t₀ (t₀ + δ)) measurableSet_Ioo

private lemma intervalIntegral_shift_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t₀ s : ℝ) :
    ∫ r in (0 : ℝ)..s, f (t₀ + r) = ∫ τ in t₀..(t₀ + s), f τ := by
  have h := intervalIntegral.integral_comp_add_left f t₀ (a := 0) (b := s)
  rwa [add_zero] at h

private lemma seq_tendsto_endpoint {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ x : ℕ → ℝ, (∀ n, 0 < x n) ∧ (∀ n, x n < t₀) ∧ Tendsto x atTop (nhds t₀) := by
  refine ⟨fun n ↦ t₀ - t₀ / (n + 2 : ℝ), fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · have hn : (2 : ℝ) ≤ n + 2 := by exact_mod_cast Nat.le_add_left 2 n
    linarith [div_lt_self ht₀ (by linarith : (1 : ℝ) < n + 2)]
  · have : 0 < t₀ / (n + 2 : ℝ) := by positivity
    linarith
  · simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))

/-! ### 1. Time-Translation / Tail Restriction (`CoupledVoCSolution.tail`) -/
section TailSec
variable {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m} {t₀ δ : ℝ}
  (ht₀ : 0 < t₀) (hδ : 0 < δ) {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
  (sol : CoupledVoCSolution b inp (add_pos ht₀ hδ) B₀ L₀)

private lemma memLp_tail_vFun :
    MemLp (fun r : ℝ ↦ sol.magVal (t₀ + r)) 2 (volume.restrict (Ioo 0 δ)) :=
  ((Lp.memLp sol.magVal).mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo_left ht₀.le) le_rfl)).comp_measurePreserving
    (measurePreserving_add_Ioo t₀ δ)

private def tailMagVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ)) :=
  (memLp_tail_vFun ht₀ hδ sol).toLp _

private def tailMagCont : C(Icc 0 δ, MagneticEnergySpace b) :=
  ⟨fun s ↦ sol.magCont ⟨t₀ + s.1, by linarith [s.2.1], by linarith [s.2.2]⟩,
    sol.magCont.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩

private def tailAngMom : C(Icc 0 δ, ℝ) :=
  ⟨fun s ↦ sol.angMom ⟨t₀ + s.1, by linarith [s.2.1], by linarith [s.2.2]⟩,
    sol.angMom.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩

private lemma tail_forcing_eq {r : ℝ} (hr : r ∈ Icc 0 δ) :
    coupledForcing b (inp.shift t₀ ht₀.le) hδ (tailMagCont ht₀ hδ sol) (tailAngMom ht₀ hδ sol) r =
      coupledForcing b inp (add_pos ht₀ hδ) sol.magCont sol.angMom (t₀ + r) := by
  have hrT : t₀ + r ∈ Icc 0 (t₀ + δ) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  simp only [coupledForcing, BrakeInputs.shift_coilCurrent, Set.projIcc_of_mem hδ.le hr,
    Set.projIcc_of_mem (add_pos ht₀ hδ).le hrT]; rfl

private lemma tail_voc_mag (s : Icc 0 δ) :
    FiniteDissipationSpace.gelfandEmbedL b (tailMagCont ht₀ hδ sol s) =
      FiniteDissipationSpace.gelfandEmbedL b
        ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (s : ℝ)
          (sol.magCont ⟨t₀, ht₀.le, by linarith⟩)) +
      ∫ r in (0 : ℝ)..(s : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((s : ℝ) - r)
          (coupledForcing b (inp.shift t₀ ht₀.le) hδ (tailMagCont ht₀ hδ sol)
            (tailAngMom ht₀ hδ sol) r) := by
  have hT := add_pos ht₀ hδ
  let S := (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup
  let Tsg := (mqsSemigroup b).toStronglyContinuousSemigroup
  let F := coupledForcing b inp hT sol.magCont sol.angMom
  let F_tail := coupledForcing b (inp.shift t₀ ht₀.le) hδ
    (tailMagCont ht₀ hδ sol) (tailAngMom ht₀ hδ sol)
  let t : Icc 0 (t₀ + δ) := ⟨t₀ + s.1, by linarith [s.2.1], by linarith [s.2.2]⟩
  let t₀_mem : Icc 0 (t₀ + δ) := ⟨t₀, ht₀.le, by linarith⟩
  have hF_mem : MemLp F 2 (volume.restrict (Ioo 0 (t₀ + δ))) :=
    memLp_coupled_forcing b inp hT sol.magCont sol.angMom
  have hcomm := (S.realOperator s.1).intervalIntegral_comp_comm <|
    intervalIntegrable_extrapolated_realOperator b hF_mem le_rfl ht₀.le (by linarith) (t := t₀)
  have hterm1 : FiniteDissipationSpace.gelfandEmbedL b
        (Tsg.realOperator s.1 (sol.magCont t₀_mem)) =
      FiniteDissipationSpace.gelfandEmbedL b (Tsg.realOperator t.1 B₀) +
        ∫ τ in (0 : ℝ)..t₀, S.realOperator (t.1 - τ) (F τ) := by
    rw [mqs_gelfand_comm, sol.voc_mag t₀_mem, map_add, ← mqs_gelfand_comm,
      ← Tsg.realOperator_add_apply s.1 t₀ s.2.1 ht₀.le B₀,
      show (s : ℝ) + t₀ = t.1 by dsimp [t]; ring]
    refine congrArg (_ + ·) <| hcomm.symm.trans <| intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht₀.le] at hτ
    exact (S.realOperator_add_apply s.1 (t₀ - τ) s.2.1 (sub_nonneg.mpr hτ.2) (F τ)).symm.trans <|
      by rw [show s.1 + (t₀ - τ) = t.1 - τ by dsimp [t]; ring]
  have hterm2 : ∫ r in (0 : ℝ)..s.1, S.realOperator (s.1 - r) (F_tail r) =
      ∫ τ in t₀..t.1, S.realOperator (t.1 - τ) (F τ) := by
    calc ∫ r in (0 : ℝ)..s.1, S.realOperator (s.1 - r) (F_tail r)
        = ∫ r in (0 : ℝ)..s.1, S.realOperator (t.1 - (t₀ + r)) (F (t₀ + r)) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le s.2.1] at hr
          have hrδ : r ∈ Icc 0 δ := ⟨hr.1, hr.2.trans s.2.2⟩
          dsimp only [F_tail, F]
          rw [tail_forcing_eq ht₀ hδ sol hrδ, show t.1 - (t₀ + r) = s.1 - r by dsimp [t]; ring]
      _ = ∫ τ in t₀..t.1, S.realOperator (t.1 - τ) (F τ) :=
          intervalIntegral_shift_eq (fun τ ↦ S.realOperator (t.1 - τ) (F τ)) t₀ s.1
  have hIa := intervalIntegrable_extrapolated_realOperator b hF_mem le_rfl ht₀.le
    (by linarith) (t := t.1)
  have hIb := intervalIntegrable_extrapolated_realOperator b hF_mem ht₀.le
    (show t₀ ≤ t.1 by dsimp [t]; linarith [s.2.1]) t.2.2 (t := t.1)
  exact (sol.voc_mag t).trans <| by
    change FiniteDissipationSpace.gelfandEmbedL b (Tsg.realOperator t.1 B₀) +
        ∫ τ in (0 : ℝ)..t.1, S.realOperator (t.1 - τ) (F τ) =
      FiniteDissipationSpace.gelfandEmbedL b (Tsg.realOperator s.1 (sol.magCont t₀_mem)) +
        ∫ r in (0 : ℝ)..s.1, S.realOperator (s.1 - r) (F_tail r)
    rw [hterm1, hterm2, add_assoc, intervalIntegral.integral_add_adjacent_intervals hIa hIb]

private lemma tail_voc_angMom (s : Icc 0 δ) :
    tailAngMom ht₀ hδ sol s =
      sol.angMom ⟨t₀, ht₀.le, by linarith⟩ +
      (∫ r in (0 : ℝ)..(s : ℝ), torqueIntegrand b hδ
        (tailMagCont ht₀ hδ sol) (tailMagVal ht₀ hδ sol) r) +
      ∫ r in (0 : ℝ)..(s : ℝ), (inp.shift t₀ ht₀.le).externalTorque r := by
  have hT := add_pos ht₀ hδ
  let t : Icc 0 (t₀ + δ) := ⟨t₀ + s.1, by linarith [s.2.1], by linarith [s.2.2]⟩
  let t₀_mem : Icc 0 (t₀ + δ) := ⟨t₀, ht₀.le, by linarith⟩
  let q := torqueIntegrand b hT sol.magCont sol.magVal
  let q_tail := torqueIntegrand b hδ (tailMagCont ht₀ hδ sol) (tailMagVal ht₀ hδ sol)
  have ht_ge : t₀ ≤ t.1 := by dsimp [t]; linarith [s.2.1]
  have hTq2 : ∫ r in (0 : ℝ)..s.1, q_tail r = ∫ τ in t₀..t.1, q τ := by
    have hshift : ∫ r in (0 : ℝ)..s.1, q_tail r = ∫ r in (0 : ℝ)..s.1, q (t₀ + r) := by
      rw [intervalIntegral.integral_of_le s.2.1, intervalIntegral.integral_of_le s.2.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right s.2.2) le_rfl)
          (memLp_tail_vFun ht₀ hδ sol).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with r hv hr
      have hr_mem : r ∈ Icc 0 δ := ⟨hr.1.le, hr.2.le.trans s.2.2⟩
      have hτ_mem : t₀ + r ∈ Icc 0 (t₀ + δ) := ⟨by linarith [hr.1], by linarith [hr.2, s.2.2]⟩
      change torqueMap b (tailMagCont ht₀ hδ sol (Set.projIcc 0 δ hδ.le r))
          (diskCurrentObsL b (tailMagVal ht₀ hδ sol r)) =
        torqueMap b (sol.magCont (Set.projIcc 0 (t₀ + δ) hT.le (t₀ + r)))
          (diskCurrentObsL b (sol.magVal (t₀ + r)))
      dsimp only [tailMagVal, tailMagCont]
      rw [hv, Set.projIcc_of_mem hδ.le hr_mem, Set.projIcc_of_mem hT.le hτ_mem]
      rfl
    exact hshift.trans (intervalIntegral_shift_eq q t₀ s.1)
  have hExt2 : ∫ r in (0 : ℝ)..s.1, (inp.shift t₀ ht₀.le).externalTorque r =
      ∫ τ in t₀..t.1, inp.externalTorque τ := by
    have h1 : (fun r ↦ (inp.shift t₀ ht₀.le).externalTorque r) =
        fun r ↦ inp.externalTorque (t₀ + r) :=
      funext fun r ↦ BrakeInputs.shift_externalTorque inp t₀ ht₀.le r
    rw [h1]
    exact intervalIntegral_shift_eq inp.externalTorque t₀ s.1
  have hT_int := integrableOn_torque_comp b hT sol.magVal sol.magCont
  have hM_int := inp.externalTorque_locL1 (t₀ + δ) hT
  have hTq_add := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_Ioo_mono hT_int le_rfl ht₀.le (by linarith))
    (intervalIntegrable_Ioo_mono hT_int ht₀.le ht_ge t.2.2)
  have hExt_add := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_Ioo_mono hM_int le_rfl ht₀.le (by linarith))
    (intervalIntegrable_Ioo_mono hM_int ht₀.le ht_ge t.2.2)
  have h1 := sol.voc_angMom t₀_mem
  have h2 := sol.voc_angMom t
  change sol.angMom t = sol.angMom t₀_mem + (∫ r in (0 : ℝ)..s.1, q_tail r) +
    ∫ r in (0 : ℝ)..s.1, (inp.shift t₀ ht₀.le).externalTorque r
  rw [hTq2, hExt2]; linarith

/-- Time-translation / tail restriction of a `CoupledVoCSolution` on $[0, t_0 + \delta]$ to
$[t_0, t_0 + \delta]$, reparametrized on $[0, \delta]$ for `inp.shift t₀`. -/
def CoupledVoCSolution.tail :
    CoupledVoCSolution b (inp.shift t₀ ht₀.le) hδ
      (sol.magCont ⟨t₀, ht₀.le, by linarith⟩) (sol.angMom ⟨t₀, ht₀.le, by linarith⟩) where
  magVal := tailMagVal ht₀ hδ sol
  magCont := tailMagCont ht₀ hδ sol
  mag_compat := by
    have hcompat_tail : ∀ᵐ τ ∂volume.restrict (Ioo t₀ (t₀ + δ)),
        FiniteDissipationSpace.fieldL b (sol.magVal τ) =
          sol.magCont (Set.projIcc 0 (t₀ + δ) (add_pos ht₀ hδ).le τ) :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ht₀.le) le_rfl) sol.mag_compat
    filter_upwards [(memLp_tail_vFun ht₀ hδ sol).coeFn_toLp,
      (measurePreserving_add_Ioo t₀ δ).quasiMeasurePreserving.ae hcompat_tail,
      ae_restrict_mem measurableSet_Ioo] with r h1 h2 hτ
    dsimp only [tailMagVal, tailMagCont]
    rw [h1, h2, Set.projIcc_of_mem hδ.le ⟨hτ.1.le, hτ.2.le⟩,
      Set.projIcc_of_mem (add_pos ht₀ hδ).le ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]; rfl
  angMom := tailAngMom ht₀ hδ sol
  voc_mag := tail_voc_mag ht₀ hδ sol
  voc_angMom := tail_voc_angMom ht₀ hδ sol

/-- Evaluation of `(CoupledVoCSolution.tail ...).magCont`. -/
theorem CoupledVoCSolution.tail_magCont (s : Icc 0 δ) :
    (sol.tail ht₀ hδ).magCont s =
      sol.magCont ⟨t₀ + s.1, by linarith [s.2.1], by linarith [s.2.2]⟩ := by rfl

/-- Evaluation of `(CoupledVoCSolution.tail ...).angMom`. -/
theorem CoupledVoCSolution.tail_angMom (s : Icc 0 δ) :
    (sol.tail ht₀ hδ).angMom s =
      sol.angMom ⟨t₀ + s.1, by linarith [s.2.1], by linarith [s.2.2]⟩ := by rfl
end TailSec

/-! ### 2. Local and Interval Uniqueness (`coupledVoCSolution_unique`) -/
section UniquenessSec

private def changeInit {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {δ : ℝ} {hδ : 0 < δ} {B₁ B₂ : MagneticEnergySpace b} {L₁ L₂ : ℝ}
    (hB : B₁ = B₂) (hL : L₁ = L₂) (sol : CoupledVoCSolution b inp hδ B₁ L₁) :
    CoupledVoCSolution b inp hδ B₂ L₂ where
  magVal := sol.magVal
  magCont := sol.magCont
  mag_compat := sol.mag_compat
  angMom := sol.angMom
  voc_mag := hB ▸ sol.voc_mag
  voc_angMom := hL ▸ sol.voc_angMom

private lemma mem_picardBall_of_bounds {m : ℕ} {b : EddyCurrentBrake m} {η R : ℝ}
    {B : C(Icc 0 η, MagneticEnergySpace b)} {L : C(Icc 0 η, ℝ)} (hR : 0 ≤ R)
    (hB : ∀ t, ‖B t‖ ≤ 2 * R) (hL : ∀ t, ‖L t‖ ≤ 2 * R) :
    ((B, L) : PicardState b η) ∈ picardBall b η R :=
  mem_picardBall_iff.mpr <| max_le
    ((ContinuousMap.norm_le _ (by positivity)).mpr hB)
    ((ContinuousMap.norm_le _ (by positivity)).mpr hL)

private lemma shift_coilCurrent_norm_le {m : ℕ} (inp : BrakeInputs m) {δ t₀ η : ℝ}
    (hδ : 0 < δ) (ht₀ : 0 ≤ t₀) (hη : 0 < η) (ht₀η : t₀ + η ≤ δ) :
    ‖((inp.shift t₀ ht₀).coilCurrent_locL2 η hη).toLp (inp.shift t₀ ht₀).coilCurrent‖ ≤
      ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [memLp_toLp_norm_sq_eq_integral, memLp_toLp_norm_sq_eq_integral,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη.le]
  have hcomp : ∫ r in (0 : ℝ)..η, ‖(inp.shift t₀ ht₀).coilCurrent r‖ ^ 2 =
      ∫ τ in Ioo t₀ (t₀ + η), ‖inp.coilCurrent τ‖ ^ 2 := by
    have h1 : (fun r ↦ ‖(inp.shift t₀ ht₀).coilCurrent r‖ ^ 2) =
        fun r ↦ ‖inp.coilCurrent (t₀ + r)‖ ^ 2 :=
      funext fun r ↦ by rw [BrakeInputs.shift_coilCurrent]
    rw [h1, intervalIntegral_shift_eq (fun τ ↦ ‖inp.coilCurrent τ‖ ^ 2) t₀ η,
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  rw [hcomp]
  exact setIntegral_mono_set
    ((memLp_two_iff_integrable_sq_norm (inp.coilCurrent_locL2 δ hδ).aestronglyMeasurable).mp
      (inp.coilCurrent_locL2 δ hδ))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall (Ioo_subset_Ioo ht₀ ht₀η))

private lemma shift_externalTorque_integral_le {m : ℕ} (inp : BrakeInputs m) {δ t₀ η : ℝ}
    (hδ : 0 < δ) (ht₀ : 0 ≤ t₀) (hη : 0 < η) (ht₀η : t₀ + η ≤ δ) :
    ∫ r in (0 : ℝ)..η, |(inp.shift t₀ ht₀).externalTorque r| ≤
      ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ| := by
  have hcomp : ∫ r in (0 : ℝ)..η, |(inp.shift t₀ ht₀).externalTorque r| =
      ∫ τ in Ioo t₀ (t₀ + η), |inp.externalTorque τ| := by
    have h1 : (fun r ↦ |(inp.shift t₀ ht₀).externalTorque r|) =
        fun r ↦ |inp.externalTorque (t₀ + r)| :=
      funext fun r ↦ by rw [BrakeInputs.shift_externalTorque]
    rw [h1, intervalIntegral_shift_eq (fun τ ↦ |inp.externalTorque τ|) t₀ η,
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  rw [hcomp, intervalIntegral.integral_of_le hδ.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_set (inp.externalTorque_locL1 δ hδ).abs
    (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall (Ioo_subset_Ioo ht₀ ht₀η))

/-- Local and interval uniqueness of `CoupledVoCSolution` on any common interval $[0, \delta]$
(`prop:local_solvability_integral_system`, `paper_weak.tex`, lines 2997–3003). -/
theorem coupledVoCSolution_unique {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {δ : ℝ} {hδ : 0 < δ} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (sol₁ sol₂ : CoupledVoCSolution b inp hδ B₀ L₀) : sol₁ = sol₂ := by
  let S : Set ℝ := { t : ℝ | ∃ ht : t ∈ Icc 0 δ,
    ∀ s : Icc 0 δ, s.1 ≤ t → sol₁.magCont s = sol₂.magCont s ∧ sol₁.angMom s = sol₂.angMom s }
  have h0_mem : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr hδ.le, fun s hs ↦ by
    have hs0 : s = ⟨0, left_mem_Icc.mpr hδ.le⟩ := Subtype.ext (le_antisymm hs s.2.1)
    subst hs0
    exact ⟨sol₁.mag_init.trans sol₂.mag_init.symm, sol₁.angMom_init.trans sol₂.angMom_init.symm⟩⟩
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := ⟨δ, fun _ ⟨ht, _⟩ ↦ ht.2⟩
  let t_star := sSup S
  have ht_star_nonneg : 0 ≤ t_star := le_csSup hS_bdd h0_mem
  have ht_star_le : t_star ≤ δ := csSup_le hS_ne fun _ ⟨ht, _⟩ ↦ ht.2
  have ht_star_mem : t_star ∈ S := by
    refine ⟨⟨ht_star_nonneg, ht_star_le⟩, fun s hs ↦ ?_⟩
    rcases lt_or_eq_of_le hs with hlt | heq
    · obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hS_ne hlt; exact htS.2 s hst.le
    · rcases eq_or_lt_of_le ht_star_nonneg with ht0 | ht_pos
      · have hs0 : s = ⟨0, left_mem_Icc.mpr hδ.le⟩ := Subtype.ext (heq.trans ht0.symm)
        subst hs0
        exact ⟨sol₁.mag_init.trans sol₂.mag_init.symm, sol₁.angMom_init.trans sol₂.angMom_init.symm⟩
      · obtain ⟨x, hx_pos, hx_lt, hx_tend⟩ := seq_tendsto_endpoint ht_pos
        let y : ℕ → Icc 0 δ := fun n ↦ ⟨x n, (hx_pos n).le, (hx_lt n).le.trans ht_star_le⟩
        have hy_tend : Tendsto y atTop (nhds s) := by
          rw [tendsto_subtype_rng]; simpa only [y, heq] using hx_tend
        have hy_eq : ∀ n, sol₁.magCont (y n) = sol₂.magCont (y n) ∧
            sol₁.angMom (y n) = sol₂.angMom (y n) := fun n ↦ by
          obtain ⟨t, htS, hyt⟩ := exists_lt_of_lt_csSup hS_ne (hx_lt n); exact htS.2 (y n) hyt.le
        exact ⟨tendsto_nhds_unique (sol₁.magCont.continuous.continuousAt.tendsto.comp hy_tend)
            ((sol₂.magCont.continuous.continuousAt.tendsto.comp hy_tend).congr
              fun n ↦ (hy_eq n).1.symm),
          tendsto_nhds_unique (sol₁.angMom.continuous.continuousAt.tendsto.comp hy_tend)
            ((sol₂.angMom.continuous.continuousAt.tendsto.comp hy_tend).congr
              fun n ↦ (hy_eq n).2.symm)⟩
  have ht_star_eq : t_star = δ := by
    by_contra hne
    have ht_lt : t_star < δ := lt_of_le_of_ne ht_star_le hne
    let c_bio := picardInputConst b
    have hc_bio := picardInputConst_pos b
    let M1 : ℝ := max ‖sol₁.magCont‖ ‖sol₂.magCont‖
    let M2 : ℝ := max ‖sol₁.angMom‖ ‖sol₂.angMom‖
    let R : ℝ := 1 + (1 + c_bio) * M1 + M2 +
      c_bio * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ +
      ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|
    have hM1 : 0 ≤ M1 := le_trans (norm_nonneg _) (le_max_left _ _)
    have hM2 : 0 ≤ M2 := le_trans (norm_nonneg _) (le_max_left _ _)
    have hMint : 0 ≤ ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ| :=
      intervalIntegral.integral_nonneg (μ := volume) hδ.le fun _ _ ↦ abs_nonneg _
    have hcM1 : 0 ≤ (1 + c_bio) * M1 := mul_nonneg (by positivity) hM1
    have hc_coil : 0 ≤ c_bio * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ :=
      mul_nonneg hc_bio.le (norm_nonneg _)
    have hR : 1 ≤ R := by dsimp only [R]; linarith
    have hM1_2R : M1 ≤ 2 * R := by
      have hcbM1 : 0 ≤ c_bio * M1 := mul_nonneg hc_bio.le hM1
      dsimp only [R]; linarith
    have hM2_2R : M2 ≤ 2 * R := by dsimp only [R]; linarith
    obtain ⟨δ₀, hδ₀, hpic⟩ := exists_picard_contraction_params b R hR
    let η : ℝ := min (δ - t_star) δ₀
    have hη : 0 < η := lt_min (sub_pos.mpr ht_lt) hδ₀
    have hη_le_δ₀ : η ≤ δ₀ := min_le_right _ _
    have ht_η_le : t_star + η ≤ δ := by linarith [min_le_left (δ - t_star) δ₀]
    have hR_data : ∀ (ht₀ : 0 ≤ t_star),
        (1 + picardInputConst b) * ‖sol₁.magCont ⟨t_star, ht_star_mem.1⟩‖ +
          |sol₁.angMom ⟨t_star, ht_star_mem.1⟩| +
          picardInputConst b * ‖((inp.shift t_star ht₀).coilCurrent_locL2 η hη).toLp
            (inp.shift t_star ht₀).coilCurrent‖ +
          (∫ r in (0 : ℝ)..η, |(inp.shift t_star ht₀).externalTorque r|) ≤ R := fun ht₀ ↦ by
      have hB : ‖sol₁.magCont ⟨t_star, ht_star_mem.1⟩‖ ≤ M1 :=
        (sol₁.magCont.norm_coe_le_norm _).trans (le_max_left _ _)
      have hL : |sol₁.angMom ⟨t_star, ht_star_mem.1⟩| ≤ M2 :=
        (sol₁.angMom.norm_coe_le_norm _).trans (le_max_left _ _)
      have hi := shift_coilCurrent_norm_le inp hδ ht₀ hη ht_η_le
      have hM := shift_externalTorque_integral_le inp hδ ht₀ hη ht_η_le
      have h1 : (1 + c_bio) * ‖sol₁.magCont ⟨t_star, ht_star_mem.1⟩‖ ≤ (1 + c_bio) * M1 :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      have h2 : c_bio * ‖((inp.shift t_star ht₀).coilCurrent_locL2 η hη).toLp
            (inp.shift t_star ht₀).coilCurrent‖ ≤
          c_bio * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ :=
        mul_le_mul_of_nonneg_left hi hc_bio.le
      change (1 + c_bio) * ‖sol₁.magCont ⟨t_star, ht_star_mem.1⟩‖ +
          |sol₁.angMom ⟨t_star, ht_star_mem.1⟩| +
          c_bio * ‖((inp.shift t_star ht₀).coilCurrent_locL2 η hη).toLp
            (inp.shift t_star ht₀).coilCurrent‖ +
          (∫ r in (0 : ℝ)..η, |(inp.shift t_star ht₀).externalTorque r|) ≤ R
      dsimp only [R]; linarith
    rcases eq_or_lt_of_le ht_star_nonneg with ht0 | ht_pos
    · have hη_le : η ≤ δ := by linarith
      let s₁ := sol₁.restrict hη hη_le
      let s₂ := sol₂.restrict hη hη_le
      let p₁ : PicardState b η := (s₁.magCont, s₁.angMom)
      let p₂ : PicardState b η := (s₂.magCont, s₂.angMom)
      have hp₁ : p₁ ∈ picardBall b η R := mem_picardBall_of_bounds (by linarith)
        (fun t ↦ by
          change ‖(sol₁.restrict hη hη_le).magCont t‖ ≤ _
          rw [sol₁.restrict_magCont]
          exact ((sol₁.magCont.norm_coe_le_norm _).trans (le_max_left _ _)).trans hM1_2R)
        (fun t ↦ by
          change ‖(sol₁.restrict hη hη_le).angMom t‖ ≤ _
          rw [sol₁.restrict_angMom]
          exact ((sol₁.angMom.norm_coe_le_norm _).trans (le_max_left _ _)).trans hM2_2R)
      have hp₂ : p₂ ∈ picardBall b η R := mem_picardBall_of_bounds (by linarith)
        (fun t ↦ by
          change ‖(sol₂.restrict hη hη_le).magCont t‖ ≤ _
          rw [sol₂.restrict_magCont]
          exact ((sol₂.magCont.norm_coe_le_norm _).trans (le_max_right _ _)).trans hM1_2R)
        (fun t ↦ by
          change ‖(sol₂.restrict hη hη_le).angMom t‖ ≤ _
          rw [sol₂.restrict_angMom]
          exact ((sol₂.angMom.norm_coe_le_norm _).trans (le_max_right _ _)).trans hM2_2R)
      have hR_data₀ : (1 + picardInputConst b) * ‖B₀‖ + |L₀| +
          picardInputConst b * ‖(inp.coilCurrent_locL2 η hη).toLp inp.coilCurrent‖ +
          (∫ r in (0 : ℝ)..η, |inp.externalTorque r|) ≤ R := by
        have hB0 : ‖B₀‖ ≤ M1 := by
          rw [← sol₁.mag_init]; exact (sol₁.magCont.norm_coe_le_norm _).trans (le_max_left _ _)
        have hL0 : |L₀| ≤ M2 := by
          rw [← sol₁.angMom_init]; exact (sol₁.angMom.norm_coe_le_norm _).trans (le_max_left _ _)
        have hi0 : ‖(inp.coilCurrent_locL2 η hη).toLp inp.coilCurrent‖ ≤
            ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ := by
          have h := shift_coilCurrent_norm_le inp hδ le_rfl hη (by linarith)
          have heq : ((inp.shift 0 le_rfl).coilCurrent_locL2 η hη).toLp
              (inp.shift 0 le_rfl).coilCurrent =
              (inp.coilCurrent_locL2 η hη).toLp inp.coilCurrent := by
            apply Lp.ext
            filter_upwards [((inp.shift 0 le_rfl).coilCurrent_locL2 η hη).coeFn_toLp,
              (inp.coilCurrent_locL2 η hη).coeFn_toLp] with τ h1 h2
            rw [h1, h2, BrakeInputs.shift_coilCurrent, zero_add]
          rwa [heq] at h
        have hM0 : ∫ r in (0 : ℝ)..η, |inp.externalTorque r| ≤
            ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ| := by
          have h := shift_externalTorque_integral_le inp hδ le_rfl hη (by linarith)
          have heq : ∫ r in (0 : ℝ)..η, |(inp.shift 0 le_rfl).externalTorque r| =
              ∫ r in (0 : ℝ)..η, |inp.externalTorque r| :=
            intervalIntegral.integral_congr fun r _ ↦ by
              rw [BrakeInputs.shift_externalTorque, zero_add]
          rwa [heq] at h
        have h1 : (1 + c_bio) * ‖B₀‖ ≤ (1 + c_bio) * M1 :=
          mul_le_mul_of_nonneg_left hB0 (by positivity)
        have h2 : c_bio * ‖(inp.coilCurrent_locL2 η hη).toLp inp.coilCurrent‖ ≤
            c_bio * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ :=
          mul_le_mul_of_nonneg_left hi0 hc_bio.le
        change (1 + c_bio) * ‖B₀‖ + |L₀| +
            c_bio * ‖(inp.coilCurrent_locL2 η hη).toLp inp.coilCurrent‖ +
            (∫ r in (0 : ℝ)..η, |inp.externalTorque r|) ≤ R
        dsimp only [R]; linarith
      have hdist := (hpic inp hη hη_le_δ₀ B₀ L₀ hR_data₀).2 p₁ p₂ hp₁ hp₂
      have hfix₁ : picardStep b inp hη B₀ L₀ p₁ = p₁ := picardFixed_of_coupledVoCSolution s₁
      have hfix₂ : picardStep b inp hη B₀ L₀ p₂ = p₂ := picardFixed_of_coupledVoCSolution s₂
      rw [hfix₁, hfix₂] at hdist
      have hp_eq : p₁ = p₂ := dist_eq_zero.mp (by linarith [dist_nonneg (x := p₁) (y := p₂)])
      have hη_mem : η ∈ S := ⟨⟨hη.le, hη_le⟩, fun s hs ↦
        ⟨(sol₁.restrict_magCont hη hη_le ⟨s.1, s.2.1, hs⟩).symm.trans
            ((congrArg (fun p : PicardState b η ↦ p.1 ⟨s.1, s.2.1, hs⟩) hp_eq).trans
              (sol₂.restrict_magCont hη hη_le ⟨s.1, s.2.1, hs⟩)),
          (sol₁.restrict_angMom hη hη_le ⟨s.1, s.2.1, hs⟩).symm.trans
            ((congrArg (fun p : PicardState b η ↦ p.2 ⟨s.1, s.2.1, hs⟩) hp_eq).trans
              (sol₂.restrict_angMom hη hη_le ⟨s.1, s.2.1, hs⟩))⟩⟩
      linarith [le_csSup hS_bdd hη_mem]
    · let r₁ := sol₁.restrict (add_pos ht_pos hη) ht_η_le
      let r₂ := sol₂.restrict (add_pos ht_pos hη) ht_η_le
      let B_init := sol₁.magCont ⟨t_star, ht_star_mem.1⟩
      let L_init := sol₁.angMom ⟨t_star, ht_star_mem.1⟩
      have hB_init₁ : r₁.magCont ⟨t_star, ht_pos.le, by linarith⟩ = B_init :=
        sol₁.restrict_magCont (add_pos ht_pos hη) ht_η_le ⟨t_star, ht_pos.le, by linarith⟩
      have hL_init₁ : r₁.angMom ⟨t_star, ht_pos.le, by linarith⟩ = L_init :=
        sol₁.restrict_angMom (add_pos ht_pos hη) ht_η_le ⟨t_star, ht_pos.le, by linarith⟩
      have hB_init₂ : r₂.magCont ⟨t_star, ht_pos.le, by linarith⟩ = B_init :=
        (sol₂.restrict_magCont (add_pos ht_pos hη) ht_η_le
          ⟨t_star, ht_pos.le, by linarith⟩).trans
          (ht_star_mem.2 ⟨t_star, ht_star_mem.1⟩ le_rfl).1.symm
      have hL_init₂ : r₂.angMom ⟨t_star, ht_pos.le, by linarith⟩ = L_init :=
        (sol₂.restrict_angMom (add_pos ht_pos hη) ht_η_le
          ⟨t_star, ht_pos.le, by linarith⟩).trans
          (ht_star_mem.2 ⟨t_star, ht_star_mem.1⟩ le_rfl).2.symm
      let s₁ : CoupledVoCSolution b (inp.shift t_star ht_pos.le) hη B_init L_init :=
        changeInit hB_init₁ hL_init₁ (r₁.tail ht_pos hη)
      let s₂ : CoupledVoCSolution b (inp.shift t_star ht_pos.le) hη B_init L_init :=
        changeInit hB_init₂ hL_init₂ (r₂.tail ht_pos hη)
      let p₁ : PicardState b η := (s₁.magCont, s₁.angMom)
      let p₂ : PicardState b η := (s₂.magCont, s₂.angMom)
      have hp₁ : p₁ ∈ picardBall b η R := mem_picardBall_of_bounds (by linarith)
        (fun t ↦ by
          change ‖(r₁.tail ht_pos hη).magCont t‖ ≤ _
          rw [CoupledVoCSolution.tail_magCont, sol₁.restrict_magCont]
          exact ((sol₁.magCont.norm_coe_le_norm _).trans (le_max_left _ _)).trans hM1_2R)
        (fun t ↦ by
          change ‖(r₁.tail ht_pos hη).angMom t‖ ≤ _
          rw [CoupledVoCSolution.tail_angMom, sol₁.restrict_angMom]
          exact ((sol₁.angMom.norm_coe_le_norm _).trans (le_max_left _ _)).trans hM2_2R)
      have hp₂ : p₂ ∈ picardBall b η R := mem_picardBall_of_bounds (by linarith)
        (fun t ↦ by
          change ‖(r₂.tail ht_pos hη).magCont t‖ ≤ _
          rw [CoupledVoCSolution.tail_magCont, sol₂.restrict_magCont]
          exact ((sol₂.magCont.norm_coe_le_norm _).trans (le_max_right _ _)).trans hM1_2R)
        (fun t ↦ by
          change ‖(r₂.tail ht_pos hη).angMom t‖ ≤ _
          rw [CoupledVoCSolution.tail_angMom, sol₂.restrict_angMom]
          exact ((sol₂.angMom.norm_coe_le_norm _).trans (le_max_right _ _)).trans hM2_2R)
      have hdist := (hpic (inp.shift t_star ht_pos.le) hη hη_le_δ₀ B_init L_init
        (hR_data ht_pos.le)).2 p₁ p₂ hp₁ hp₂
      have hfix₁ : picardStep b (inp.shift t_star ht_pos.le) hη B_init L_init p₁ = p₁ :=
        picardFixed_of_coupledVoCSolution s₁
      have hfix₂ : picardStep b (inp.shift t_star ht_pos.le) hη B_init L_init p₂ = p₂ :=
        picardFixed_of_coupledVoCSolution s₂
      rw [hfix₁, hfix₂] at hdist
      have hp_eq : p₁ = p₂ := dist_eq_zero.mp (by linarith [dist_nonneg (x := p₁) (y := p₂)])
      have htη_mem : t_star + η ∈ S := ⟨⟨by linarith, ht_η_le⟩, fun s hs ↦ by
        rcases le_or_gt s.1 t_star with hle | hgt
        · exact ht_star_mem.2 s hle
        · let r : Icc 0 η := ⟨s.1 - t_star, sub_nonneg.mpr hgt.le, by linarith⟩
          have hs_eq : s = ⟨t_star + r.1, by linarith [r.2.1], by linarith [r.2.2]⟩ :=
            Subtype.ext (by dsimp [r]; ring)
          have h1 : s₁.magCont r = sol₁.magCont s := by
            change (r₁.tail ht_pos hη).magCont r = sol₁.magCont s
            rw [CoupledVoCSolution.tail_magCont, sol₁.restrict_magCont]
            exact congrArg sol₁.magCont hs_eq.symm
          have h2 : s₂.magCont r = sol₂.magCont s := by
            change (r₂.tail ht_pos hη).magCont r = sol₂.magCont s
            rw [CoupledVoCSolution.tail_magCont, sol₂.restrict_magCont]
            exact congrArg sol₂.magCont hs_eq.symm
          have h3 : s₁.angMom r = sol₁.angMom s := by
            change (r₁.tail ht_pos hη).angMom r = sol₁.angMom s
            rw [CoupledVoCSolution.tail_angMom, sol₁.restrict_angMom]
            exact congrArg sol₁.angMom hs_eq.symm
          have h4 : s₂.angMom r = sol₂.angMom s := by
            change (r₂.tail ht_pos hη).angMom r = sol₂.angMom s
            rw [CoupledVoCSolution.tail_angMom, sol₂.restrict_angMom]
            exact congrArg sol₂.angMom hs_eq.symm
          exact ⟨h1.symm.trans ((congrArg (fun p : PicardState b η ↦ p.1 r) hp_eq).trans h2),
            h3.symm.trans ((congrArg (fun p : PicardState b η ↦ p.2 r) hp_eq).trans h4)⟩⟩
      linarith [le_csSup hS_bdd htη_mem]
  exact CoupledVoCSolution.ext_cont
    (ContinuousMap.ext fun s ↦ (ht_star_mem.2 s (s.2.2.trans_eq ht_star_eq.symm)).1)
    (ContinuousMap.ext fun s ↦ (ht_star_mem.2 s (s.2.2.trans_eq ht_star_eq.symm)).2)
end UniquenessSec

/-! ### 3. Maximal Solution and Blow-Up Alternative (`prop:local_solvability_integral_system`) -/
section MaximalSec

/-- Maximal solution $(\bm B, L)$ of the integrated variation-of-constants system on
$[0, t_{\max})$ with $t_{\max} \in (0, \infty]$ (`tMax = some T` for $t_{\max} = T < \infty$,
`tMax = none` for $t_{\max} = \infty$) and blow-up alternative
(`prop:local_solvability_integral_system`, `paper_weak.tex`, lines 2683–2712). -/
structure MaximalVoCSolution {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    (B₀ : MagneticEnergySpace b) (L₀ : ℝ) where
  /-- Maximal existence time (`none` represents $t_{\max} = \infty$,
  `some T` represents $T > 0$). -/
  tMax : Option ℝ
  /-- Positivity of any finite maximal existence time $T > 0$. -/
  tMax_pos : ∀ T, tMax = some T → 0 < T
  /-- Globalized magnetic trajectory $t \mapsto \bm B(t)$ on $[0, t_{\max})$. -/
  mag : ℝ → MagneticEnergySpace b
  /-- Globalized angular momentum trajectory $t \mapsto L(t)$ on $[0, t_{\max})$. -/
  angMom : ℝ → ℝ
  /-- Family of coupled variation-of-constants solutions on every compact subinterval $[0, \delta]$
  with $0 < \delta < t_{\max}$. -/
  solOn : ∀ (δ : ℝ) (hδ : 0 < δ), (∀ T, tMax = some T → δ < T) →
    CoupledVoCSolution b inp hδ B₀ L₀
  /-- Agreement of `mag` with `(solOn δ ...).magCont` on $[0, \delta]$. -/
  mag_eq_solOn : ∀ (δ : ℝ) (hδ : 0 < δ) (hδT : ∀ T, tMax = some T → δ < T) (t : Set.Icc 0 δ),
    mag t.1 = (solOn δ hδ hδT).magCont t
  /-- Agreement of `angMom` with `(solOn δ ...).angMom` on $[0, \delta]$. -/
  angMom_eq_solOn : ∀ (δ : ℝ) (hδ : 0 < δ) (hδT : ∀ T, tMax = some T → δ < T) (t : Set.Icc 0 δ),
    angMom t.1 = (solOn δ hδ hδT).angMom t
  /-- Blow-up alternative: if $t_{\max} = T < \infty$, then
  $\limsup_{t \nearrow T} (\|\bm B(t)\|_{X_B} + |L(t)|) = \infty$. -/
  blowup : ∀ T, tMax = some T →
    Filter.limsup (fun t : ℝ ↦ ((‖mag t‖ + |angMom t| : ℝ) : EReal))
      (nhdsWithin T (Set.Iio T)) = ⊤

private lemma exists_subinterval_below {tMax : Option ℝ} {t : ℝ} (ht : 0 ≤ t)
    (htT : ∀ T, tMax = some T → t < T) :
    ∃ (δ : ℝ) (_ : 0 < δ), (∀ T, tMax = some T → δ < T) ∧ t ≤ δ := by
  cases h : tMax with
  | none =>
    exact ⟨t + 1, by linarith, ⟨fun _ hnone ↦ (by cases hnone), by linarith⟩⟩
  | some T =>
    have ht_lt : t < T := htT T h
    refine ⟨(t + T) / 2, by linarith, ⟨fun T' hT' ↦ ?_, by linarith⟩⟩
    rw [Option.some.injEq] at hT'; subst hT'; linarith

/-- Initial condition $\bm B(0) = \bm B_0$ for a `MaximalVoCSolution`. -/
theorem MaximalVoCSolution.mag_zero {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ} (msol : MaximalVoCSolution b inp B₀ L₀) :
    msol.mag 0 = B₀ := by
  obtain ⟨δ, hδ, hδT, _⟩ := exists_subinterval_below le_rfl msol.tMax_pos
  exact (msol.mag_eq_solOn δ hδ hδT ⟨0, left_mem_Icc.mpr hδ.le⟩).trans
    (msol.solOn δ hδ hδT).mag_init

/-- Initial condition $L(0) = L_0$ for a `MaximalVoCSolution`. -/
theorem MaximalVoCSolution.angMom_zero {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ} (msol : MaximalVoCSolution b inp B₀ L₀) :
    msol.angMom 0 = L₀ := by
  obtain ⟨δ, hδ, hδT, _⟩ := exists_subinterval_below le_rfl msol.tMax_pos
  exact (msol.angMom_eq_solOn δ hδ hδT ⟨0, left_mem_Icc.mpr hδ.le⟩).trans
    (msol.solOn δ hδ hδT).angMom_init

/-- Continuity of `msol.mag` on $[0, \delta]$ for $0 < \delta < t_{\max}$. -/
theorem MaximalVoCSolution.continuousOn_mag {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ} (msol : MaximalVoCSolution b inp B₀ L₀)
    {δ : ℝ} (hδ : 0 < δ) (hδT : ∀ T, msol.tMax = some T → δ < T) :
    ContinuousOn msol.mag (Icc 0 δ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Icc 0 δ).domRestrict msol.mag = (msol.solOn δ hδ hδT).magCont :=
    funext fun t ↦ msol.mag_eq_solOn δ hδ hδT t
  rw [heq]; exact (msol.solOn δ hδ hδT).magCont.continuous

/-- Continuity of `msol.angMom` on $[0, \delta]$ for $0 < \delta < t_{\max}$. -/
theorem MaximalVoCSolution.continuousOn_angMom {m : ℕ} {b : EddyCurrentBrake m}
    {inp : BrakeInputs m} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (msol : MaximalVoCSolution b inp B₀ L₀)
    {δ : ℝ} (hδ : 0 < δ) (hδT : ∀ T, msol.tMax = some T → δ < T) :
    ContinuousOn msol.angMom (Icc 0 δ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Icc 0 δ).domRestrict msol.angMom = (msol.solOn δ hδ hδT).angMom :=
    funext fun t ↦ msol.angMom_eq_solOn δ hδ hδT t
  rw [heq]; exact (msol.solOn δ hδ hδT).angMom.continuous

/-- Unboundedness of $\|\bm B(t)\|_{X_B} + |L(t)|$ on $[0, T)$ whenever $t_{\max} = T < \infty$. -/
theorem MaximalVoCSolution.unbounded_of_tMax_some {m : ℕ} {b : EddyCurrentBrake m}
    {inp : BrakeInputs m} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (msol : MaximalVoCSolution b inp B₀ L₀) {T : ℝ} (hT : msol.tMax = some T) :
    ∀ M : ℝ, ∃ t ∈ Set.Ico 0 T, M < ‖msol.mag t‖ + |msol.angMom t| := by
  intro M
  by_contra hnot
  push Not at hnot
  have hmem : Ioo 0 T ∈ nhdsWithin T (Iio T) := by
    rw [show Ioo (0 : ℝ) T = Iio T ∩ Ioi 0 by ext x; simp [and_comm]]
    exact inter_mem_nhdsWithin _ (Ioi_mem_nhds (msol.tMax_pos T hT))
  have hev : ∀ᶠ t in nhdsWithin T (Iio T),
      ((‖msol.mag t‖ + |msol.angMom t| : ℝ) : EReal) ≤ (M : EReal) :=
    Filter.eventually_of_mem hmem fun t ht ↦ EReal.coe_le_coe_iff.mpr (hnot t ⟨ht.1.le, ht.2⟩)
  have hlim := Filter.limsup_le_of_le (hf := by isBoundedDefault) hev
  rw [msol.blowup T hT] at hlim
  exact not_lt_of_ge hlim (EReal.coe_lt_top M)

private lemma maximal_blowup_proof {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    (B₀ : MagneticEnergySpace b) (L₀ : ℝ)
    (E : Set ℝ) (hE_def : E =
      { δ : ℝ | ∃ hδ : 0 < δ, Nonempty (CoupledVoCSolution b inp hδ B₀ L₀) })
    (hE_ne : E.Nonempty) (hbdd : BddAbove E) (T : ℝ) (hT_pos : 0 < T) (hT_eq : T = sSup E)
    (solOn : ∀ (δ : ℝ) (hδ : 0 < δ), δ < T → CoupledVoCSolution b inp hδ B₀ L₀)
    (mag : ℝ → MagneticEnergySpace b) (angMom : ℝ → ℝ)
    (hmag_eq : ∀ (δ : ℝ) (hδ : 0 < δ) (hδT : δ < T) (t : Icc 0 δ),
      mag t.1 = (solOn δ hδ hδT).magCont t)
    (hang_eq : ∀ (δ : ℝ) (hδ : 0 < δ) (hδT : δ < T) (t : Icc 0 δ),
      angMom t.1 = (solOn δ hδ hδT).angMom t) :
    Filter.limsup (fun t : ℝ ↦ ((‖mag t‖ + |angMom t| : ℝ) : EReal))
      (nhdsWithin T (Iio T)) = ⊤ := by
  by_contra hnot_top
  let L_lim := Filter.limsup (fun t : ℝ ↦ ((‖mag t‖ + |angMom t| : ℝ) : EReal))
    (nhdsWithin T (Iio T))
  have hL_nonneg : (0 : EReal) ≤ L_lim := by
    have hneBot : (nhdsWithin T (Iio T)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
    refine le_sInf fun a ha ↦ ?_
    have hmem : Ioo 0 T ∈ nhdsWithin T (Iio T) := by
      rw [show Ioo (0 : ℝ) T = Iio T ∩ Ioi 0 by ext x; simp [and_comm]]
      exact inter_mem_nhdsWithin _ (Ioi_mem_nhds hT_pos)
    obtain ⟨t, hta, h0t⟩ := (ha.and (Filter.eventually_of_mem hmem fun t _ ↦
      (EReal.coe_le_coe_iff.mpr (by positivity) :
        (0 : EReal) ≤ ((‖mag t‖ + |angMom t| : ℝ) : EReal)))).exists
    exact h0t.trans hta
  have hL_ne_bot : L_lim ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hL_nonneg)
  let M : ℝ := L_lim.toReal + 1
  have hL_lt_M : L_lim < (M : EReal) := by
    have hcoe : ((L_lim.toReal : ℝ) : EReal) = L_lim := EReal.coe_toReal hnot_top hL_ne_bot
    calc L_lim = ((L_lim.toReal : ℝ) : EReal) := hcoe.symm
      _ < (M : EReal) := EReal.coe_lt_coe_iff.mpr (by dsimp [M]; linarith)
  obtain ⟨a, ha_ev, ha_lt⟩ := sInf_lt_iff.mp hL_lt_M
  have hev_M : {t : ℝ | ‖mag t‖ + |angMom t| ≤ M} ∈ nhdsWithin T (Iio T) :=
    ha_ev.mono fun t ht ↦ EReal.coe_le_coe_iff.mp (ht.trans ha_lt.le)
  rw [Metric.mem_nhdsWithin_iff] at hev_M
  obtain ⟨r₀, hr₀, hr₀_spec⟩ := hev_M
  let t_a : ℝ := max 0 (T - r₀ / 2)
  have ht_a_nonneg : 0 ≤ t_a := le_max_left 0 (T - r₀ / 2)
  have ht_a_lt : t_a < T := max_lt hT_pos (by linarith)
  let δ_a : ℝ := (t_a + T) / 2
  have hδ_a : 0 < δ_a := by dsimp only [δ_a]; linarith
  have hδ_aT : δ_a < T := by dsimp only [δ_a]; linarith
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((solOn δ_a hδ_a hδ_aT).magCont.continuous.norm.add
      (solOn δ_a hδ_a hδ_aT).angMom.continuous.abs).continuousOn
  let R_star : ℝ := max 1 (max M₀ M)
  have hR_star : 0 < R_star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound_Ico : ∀ t ∈ Ico 0 T, ‖mag t‖ + |angMom t| ≤ R_star := fun t ht ↦ by
    rcases le_or_gt t t_a with hle | hgt
    · have ht_δ : t ≤ δ_a := by dsimp only [δ_a]; linarith
      rw [hmag_eq δ_a hδ_a hδ_aT ⟨t, ht.1, ht_δ⟩, hang_eq δ_a hδ_a hδ_aT ⟨t, ht.1, ht_δ⟩]
      have hb := hM₀ ⟨t, ht.1, ht_δ⟩ (mem_univ _)
      change ‖‖(solOn δ_a hδ_a hδ_aT).magCont ⟨t, ht.1, ht_δ⟩‖ +
        |(solOn δ_a hδ_a hδ_aT).angMom ⟨t, ht.1, ht_δ⟩|‖ ≤ M₀ at hb
      rw [Real.norm_of_nonneg (by positivity)] at hb
      exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hdist : t ∈ Metric.ball T r₀ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
        linarith [le_max_right (0 : ℝ) (T - r₀ / 2)]
      exact (hr₀_spec ⟨hdist, ht.2⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨δ_star, hδ_star, hunif⟩ :=
    exists_uniform_local_voc_solution b inp T R_star hT_pos hR_star
  let gap : ℝ := min (T / 2) (δ_star / 2)
  have hgap : 0 < gap := lt_min (by linarith) (by linarith)
  obtain ⟨t₀, ht₀_E, ht₀_gt⟩ := exists_lt_of_lt_csSup hE_ne (show T - gap < sSup E by linarith)
  have ht₀_le_T : t₀ ≤ T := hT_eq ▸ le_csSup hbdd ht₀_E
  rw [hE_def] at ht₀_E
  obtain ⟨ht₀, ⟨sol₁⟩⟩ := ht₀_E
  let B₁ := sol₁.magCont ⟨t₀, right_mem_Icc.mpr ht₀.le⟩
  let L₁ := sol₁.angMom ⟨t₀, right_mem_Icc.mpr ht₀.le⟩
  have hB₁L₁ : ‖B₁‖ + |L₁| ≤ R_star := by
    obtain ⟨x, hx_pos, hx_lt, hx_tend⟩ := seq_tendsto_endpoint ht₀
    let y : ℕ → Icc 0 t₀ := fun n ↦ ⟨x n, (hx_pos n).le, (hx_lt n).le⟩
    have hy_tend : Tendsto y atTop (nhds ⟨t₀, right_mem_Icc.mpr ht₀.le⟩) := by
      rw [tendsto_subtype_rng]; simpa only [y] using hx_tend
    refine le_of_tendsto'
      (((sol₁.magCont.continuous.norm.add sol₁.angMom.continuous.abs).continuousAt.tendsto).comp
        hy_tend) fun n ↦ ?_
    have hxn_lt_T : x n < T := lt_of_lt_of_le (hx_lt n) ht₀_le_T
    have huniq := coupledVoCSolution_unique
      (sol₁.restrict (hx_pos n) (hx_lt n).le) (solOn (x n) (hx_pos n) hxn_lt_T)
    have hm1 : sol₁.magCont (y n) = mag (x n) :=
      (sol₁.restrict_magCont (hx_pos n) (hx_lt n).le
          ⟨x n, right_mem_Icc.mpr (hx_pos n).le⟩).symm.trans <|
        (congrArg (fun s ↦ s.magCont ⟨x n, right_mem_Icc.mpr (hx_pos n).le⟩) huniq).trans
          (hmag_eq (x n) (hx_pos n) hxn_lt_T ⟨x n, right_mem_Icc.mpr (hx_pos n).le⟩).symm
    have hm2 : sol₁.angMom (y n) = angMom (x n) :=
      (sol₁.restrict_angMom (hx_pos n) (hx_lt n).le
          ⟨x n, right_mem_Icc.mpr (hx_pos n).le⟩).symm.trans <|
        (congrArg (fun s ↦ s.angMom ⟨x n, right_mem_Icc.mpr (hx_pos n).le⟩) huniq).trans
          (hang_eq (x n) (hx_pos n) hxn_lt_T ⟨x n, right_mem_Icc.mpr (hx_pos n).le⟩).symm
    change ‖sol₁.magCont (y n)‖ + |sol₁.angMom (y n)| ≤ R_star
    rw [hm1, hm2]; exact hbound_Ico (x n) ⟨(hx_pos n).le, hxn_lt_T⟩
  obtain ⟨sol₂⟩ := hunif ht₀.le ht₀_le_T B₁ L₁ hB₁L₁
  have hconcat_mem : t₀ + δ_star ∈ E := by
    rw [hE_def]; exact ⟨add_pos ht₀ hδ_star, ⟨sol₁.concat ht₀ hδ_star sol₂⟩⟩
  have hle_T : t₀ + δ_star ≤ T := hT_eq ▸ le_csSup hbdd hconcat_mem
  linarith [min_le_right (T / 2) (δ_star / 2)]

/-- Existence of a maximal solution (`prop:local_solvability_integral_system`,
`paper_weak.tex`, lines 2683–3048). -/
theorem exists_maximal_voc_solution {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    (B₀ : MagneticEnergySpace b) (L₀ : ℝ) :
    Nonempty (MaximalVoCSolution b inp B₀ L₀) := by
  classical
  let E : Set ℝ := { δ : ℝ | ∃ hδ : 0 < δ, Nonempty (CoupledVoCSolution b inp hδ B₀ L₀) }
  obtain ⟨δ₀, hδ₀, hsol₀⟩ := exists_local_voc_solution b inp B₀ L₀
  have hE_ne : E.Nonempty := ⟨δ₀, hδ₀, hsol₀⟩
  let tMax : Option ℝ := if BddAbove E then some (sSup E) else none
  have htMax_pos : ∀ T, tMax = some T → 0 < T := fun T hT ↦ by
    dsimp only [tMax] at hT; split_ifs at hT with hbdd
    rw [Option.some.injEq] at hT; subst hT
    exact lt_of_lt_of_le hδ₀ (le_csSup hbdd ⟨hδ₀, hsol₀⟩)
  have hex_on : ∀ (δ : ℝ) (hδ : 0 < δ), (∀ T, tMax = some T → δ < T) →
      Nonempty (CoupledVoCSolution b inp hδ B₀ L₀) := fun δ hδ hδT ↦ by
    by_cases hbdd : BddAbove E
    · have ht : tMax = some (sSup E) := ite_eq_left_iff.mpr fun h ↦ absurd hbdd h
      obtain ⟨_, ⟨_, ⟨sol₂⟩⟩, hδ_lt⟩ := exists_lt_of_lt_csSup hE_ne (hδT (sSup E) ht)
      exact ⟨sol₂.restrict hδ hδ_lt.le⟩
    · rw [not_bddAbove_iff] at hbdd
      obtain ⟨_, ⟨_, ⟨sol₂⟩⟩, hδ_lt⟩ := hbdd δ
      exact ⟨sol₂.restrict hδ hδ_lt.le⟩
  let solOn : ∀ (δ : ℝ) (hδ : 0 < δ), (∀ T, tMax = some T → δ < T) →
      CoupledVoCSolution b inp hδ B₀ L₀ := fun δ hδ hδT ↦ Classical.choice (hex_on δ hδ hδT)
  have hcompat : ∀ (δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
      (hδ₁T : ∀ T, tMax = some T → δ₁ < T) (hδ₂T : ∀ T, tMax = some T → δ₂ < T)
      (h12 : δ₁ ≤ δ₂) (t : Icc 0 δ₁),
      (solOn δ₁ hδ₁ hδ₁T).magCont t =
        (solOn δ₂ hδ₂ hδ₂T).magCont ⟨t.1, t.2.1, t.2.2.trans h12⟩ ∧
      (solOn δ₁ hδ₁ hδ₁T).angMom t =
        (solOn δ₂ hδ₂ hδ₂T).angMom ⟨t.1, t.2.1, t.2.2.trans h12⟩ :=
    fun δ₁ δ₂ hδ₁ hδ₂ hδ₁T hδ₂T h12 t ↦ by
      have heq := coupledVoCSolution_unique
        (solOn δ₁ hδ₁ hδ₁T) ((solOn δ₂ hδ₂ hδ₂T).restrict hδ₁ h12)
      exact ⟨(congrArg (fun s ↦ s.magCont t) heq).trans
          ((solOn δ₂ hδ₂ hδ₂T).restrict_magCont hδ₁ h12 t),
        (congrArg (fun s ↦ s.angMom t) heq).trans
          ((solOn δ₂ hδ₂ hδ₂T).restrict_angMom hδ₁ h12 t)⟩
  let inDom : ℝ → Prop := fun t ↦ 0 ≤ t ∧ ∀ T, tMax = some T → t < T
  let mag : ℝ → MagneticEnergySpace b := fun t ↦
    if ht : inDom t then
      let hEx := exists_subinterval_below ht.1 ht.2
      (solOn hEx.choose hEx.choose_spec.choose hEx.choose_spec.choose_spec.1).magCont
        ⟨t, ht.1, hEx.choose_spec.choose_spec.2⟩
    else 0
  let angMom : ℝ → ℝ := fun t ↦
    if ht : inDom t then
      let hEx := exists_subinterval_below ht.1 ht.2
      (solOn hEx.choose hEx.choose_spec.choose hEx.choose_spec.choose_spec.1).angMom
        ⟨t, ht.1, hEx.choose_spec.choose_spec.2⟩
    else 0
  have hagree_on : ∀ (δ : ℝ) (hδ : 0 < δ) (hδT : ∀ T, tMax = some T → δ < T) (t : Icc 0 δ),
      mag t.1 = (solOn δ hδ hδT).magCont t ∧ angMom t.1 = (solOn δ hδ hδT).angMom t :=
    fun δ hδ hδT t ↦ by
      have ht : inDom t.1 := ⟨t.2.1, fun T hT ↦ lt_of_le_of_lt t.2.2 (hδT T hT)⟩
      simp only [mag, angMom, ht, ↓reduceDIte]
      let hEx := exists_subinterval_below ht.1 ht.2
      let δ_big := max δ hEx.choose
      have hδ_big : 0 < δ_big := lt_of_lt_of_le hδ (le_max_left _ _)
      have hδ_bigT : ∀ T, tMax = some T → δ_big < T :=
        fun T hT ↦ max_lt (hδT T hT) (hEx.choose_spec.choose_spec.1 T hT)
      have c1 := hcompat hEx.choose δ_big hEx.choose_spec.choose hδ_big
        hEx.choose_spec.choose_spec.1 hδ_bigT (le_max_right _ _)
        ⟨t.1, t.2.1, hEx.choose_spec.choose_spec.2⟩
      have c2 := hcompat δ δ_big hδ hδ_big hδT hδ_bigT (le_max_left _ _) t
      exact ⟨c1.1.trans c2.1.symm, c1.2.trans c2.2.symm⟩
  refine ⟨{
    tMax := tMax, tMax_pos := htMax_pos, mag := mag, angMom := angMom, solOn := solOn
    mag_eq_solOn := fun δ hδ hδT t ↦ (hagree_on δ hδ hδT t).1
    angMom_eq_solOn := fun δ hδ hδT t ↦ (hagree_on δ hδ hδT t).2
    blowup := fun T hT ↦ by
      have hbdd : BddAbove E := by
        by_contra hnb
        have hnone : tMax = none := ite_eq_right_iff.mpr fun h ↦ absurd h hnb
        have hcontr : some T = none := hT.symm.trans hnone
        cases hcontr
      have hT_eq : T = sSup E := by
        have hsome : tMax = some (sSup E) := ite_eq_left_iff.mpr fun h ↦ absurd hbdd h
        rw [hT, Option.some.injEq] at hsome; exact hsome
      have hsubT : ∀ {δ : ℝ}, δ < T → ∀ T', tMax = some T' → δ < T' := fun hδT T' hT' ↦ by
        rw [hT, Option.some.injEq] at hT'; subst hT'; exact hδT
      exact maximal_blowup_proof b inp B₀ L₀ E rfl hE_ne hbdd T (htMax_pos T hT) hT_eq
        (fun δ hδ hδT ↦ solOn δ hδ (hsubT hδT)) mag angMom
        (fun δ hδ hδT t ↦ (hagree_on δ hδ (hsubT hδT) t).1)
        (fun δ hδ hδT t ↦ (hagree_on δ hδ (hsubT hδT) t).2)
  }⟩

private lemma maximalVoCSolution_tMax_not_lt {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (m₁ m₂ : MaximalVoCSolution b inp B₀ L₀) {T₁ : ℝ} (h₁ : m₁.tMax = some T₁)
    (h₂ : ∀ T₂, m₂.tMax = some T₂ → T₁ < T₂) : False := by
  have hT₁ : 0 < T₁ := m₁.tMax_pos T₁ h₁
  let sol₂ := m₂.solOn T₁ hT₁ h₂
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (sol₂.magCont.continuous.norm.add sol₂.angMom.continuous.abs).continuousOn
  obtain ⟨t, ht, hgt⟩ := m₁.unbounded_of_tMax_some h₁ (max M 0)
  have ht_Icc : t ∈ Icc 0 T₁ := ⟨ht.1, ht.2.le⟩
  have hagree : m₁.mag t = sol₂.magCont ⟨t, ht_Icc⟩ ∧ m₁.angMom t = sol₂.angMom ⟨t, ht_Icc⟩ := by
    rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
    · subst ht0
      exact ⟨m₁.mag_zero.trans sol₂.mag_init.symm, m₁.angMom_zero.trans sol₂.angMom_init.symm⟩
    · have htT₁ : ∀ T', m₁.tMax = some T' → t < T' := fun T' hT' ↦ by
        rw [h₁, Option.some.injEq] at hT'; subst hT'; exact ht.2
      have huniq := coupledVoCSolution_unique (m₁.solOn t ht_pos htT₁)
        (sol₂.restrict ht_pos ht.2.le)
      exact ⟨(m₁.mag_eq_solOn t ht_pos htT₁ ⟨t, right_mem_Icc.mpr ht_pos.le⟩).trans
          ((congrArg (fun s ↦ s.magCont ⟨t, right_mem_Icc.mpr ht_pos.le⟩) huniq).trans
            (sol₂.restrict_magCont ht_pos ht.2.le ⟨t, right_mem_Icc.mpr ht_pos.le⟩)),
        (m₁.angMom_eq_solOn t ht_pos htT₁ ⟨t, right_mem_Icc.mpr ht_pos.le⟩).trans
          ((congrArg (fun s ↦ s.angMom ⟨t, right_mem_Icc.mpr ht_pos.le⟩) huniq).trans
            (sol₂.restrict_angMom ht_pos ht.2.le ⟨t, right_mem_Icc.mpr ht_pos.le⟩))⟩
  rw [hagree.1, hagree.2] at hgt
  have hb := hM ⟨t, ht_Icc⟩ (mem_univ _)
  change ‖‖sol₂.magCont ⟨t, ht_Icc⟩‖ + |sol₂.angMom ⟨t, ht_Icc⟩|‖ ≤ M at hb
  rw [Real.norm_of_nonneg (by positivity)] at hb
  linarith [le_max_left M 0]

/-- Uniqueness of the maximal existence time and trajectory on $[0, t_{\max})$ for any two
`MaximalVoCSolution`s (`prop:local_solvability_integral_system`,
`paper_weak.tex`, lines 2686–2703). -/
theorem maximalVoCSolution_unique {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (m₁ m₂ : MaximalVoCSolution b inp B₀ L₀) :
    m₁.tMax = m₂.tMax ∧
      ∀ t : ℝ, (∀ T, m₁.tMax = some T → t ∈ Set.Ico 0 T) →
        (m₁.tMax = none → 0 ≤ t) →
        m₁.mag t = m₂.mag t ∧ m₁.angMom t = m₂.angMom t := by
  have htMax_eq : m₁.tMax = m₂.tMax := by
    cases h₁ : m₁.tMax with
    | none =>
      cases h₂ : m₂.tMax with
      | none => rfl
      | some T₂ =>
        exact False.elim (maximalVoCSolution_tMax_not_lt m₂ m₁ h₂
          fun _ hnone ↦ by rw [h₁] at hnone; cases hnone)
    | some T₁ =>
      cases h₂ : m₂.tMax with
      | none =>
        exact False.elim (maximalVoCSolution_tMax_not_lt m₁ m₂ h₁
          fun _ hnone ↦ by rw [h₂] at hnone; cases hnone)
      | some T₂ =>
        rcases lt_trichotomy T₁ T₂ with hlt | heq | hgt
        · exact False.elim (maximalVoCSolution_tMax_not_lt m₁ m₂ h₁ fun T' hT' ↦ by
            rw [h₂, Option.some.injEq] at hT'; subst hT'; exact hlt)
        · rw [heq]
        · exact False.elim (maximalVoCSolution_tMax_not_lt m₂ m₁ h₂ fun T' hT' ↦ by
            rw [h₁, Option.some.injEq] at hT'; subst hT'; exact hgt)
  refine ⟨htMax_eq, fun t hIco hnone ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := by
    cases h₁ : m₁.tMax with | none => exact hnone h₁ | some T => exact (hIco T h₁).1
  obtain ⟨δ, hδ, hδT₁, ht_le⟩ := exists_subinterval_below ht_nonneg fun T hT ↦ (hIco T hT).2
  have hδT₂ : ∀ T, m₂.tMax = some T → δ < T := fun T hT ↦ hδT₁ T (htMax_eq.trans hT)
  have huniq := coupledVoCSolution_unique (m₁.solOn δ hδ hδT₁) (m₂.solOn δ hδ hδT₂)
  exact ⟨(m₁.mag_eq_solOn δ hδ hδT₁ ⟨t, ht_nonneg, ht_le⟩).trans
      ((congrArg (fun s ↦ s.magCont ⟨t, ht_nonneg, ht_le⟩) huniq).trans
        (m₂.mag_eq_solOn δ hδ hδT₂ ⟨t, ht_nonneg, ht_le⟩).symm),
    (m₁.angMom_eq_solOn δ hδ hδT₁ ⟨t, ht_nonneg, ht_le⟩).trans
      ((congrArg (fun s ↦ s.angMom ⟨t, ht_nonneg, ht_le⟩) huniq).trans
        (m₂.angMom_eq_solOn δ hδ hδT₂ ⟨t, ht_nonneg, ht_le⟩).symm)⟩

/-- Combined existence and uniqueness of the maximal solution
(`prop:local_solvability_integral_system`, `paper_weak.tex`, lines 2683–3048). -/
theorem existsUnique_maximal_voc_solution {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    (B₀ : MagneticEnergySpace b) (L₀ : ℝ) :
    ∃ msol : MaximalVoCSolution b inp B₀ L₀,
      ∀ msol' : MaximalVoCSolution b inp B₀ L₀,
        msol'.tMax = msol.tMax ∧
          ∀ t : ℝ, (∀ T, msol.tMax = some T → t ∈ Set.Ico 0 T) →
            (msol.tMax = none → 0 ≤ t) →
            msol'.mag t = msol.mag t ∧ msol'.angMom t = msol.angMom t := by
  obtain ⟨msol⟩ := exists_maximal_voc_solution b inp B₀ L₀
  refine ⟨msol, fun msol' ↦ ?_⟩
  obtain ⟨ht, hagree⟩ := maximalVoCSolution_unique msol msol'
  exact ⟨ht.symm, fun t hIco hnone ↦ ⟨(hagree t hIco hnone).1.symm, (hagree t hIco hnone).2.symm⟩⟩

end MaximalSec

end Papers.arxiv_2608_05606
end
