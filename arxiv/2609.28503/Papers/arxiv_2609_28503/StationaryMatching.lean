module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.StationaryPalm.Stationarity
public import Papers.arxiv_2609_28503.NumberFluctuations
public import Papers.arxiv_2609_28503.UnrootedLimits

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Stationary Ordered Lattice Matching in the Thermodynamic Limit

This module formalizes Section 3 of Yan Ru Pei, "Uniform displacement bounds and
Gibbs limits for periodic one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean
axioms.

## Main Declarations

- `exists_weak_limit_periodicEnsembleProb`: relative compactness yields a weak accumulation point
  $\mu$ of $(\mu_N)_{N \ge 1}$ in `ProbabilityMeasure (CountingMeasure ℝ)`.
- `exists_jointSkorokhod_matching_of_weak_limit`: joint Skorokhod coupling of a subsequence
  $(U_k, q^{(k)}, \xi_k)$ to a limiting stationary ordered lattice matching $(U, q, \xi)$ with all
  finite-volume laws, almost-sure convergence, and limiting regularity/moment properties.
- `ordered_lattice_matching_of_weak_limit`: every weak accumulation point $\mu$ of
  $(\mu_N)_{N \ge 1}$ in `ProbabilityMeasure (CountingMeasure ℝ)` is realized on
  $(\mathbb{R}, \mathrm{Leb}|_{[0,1)})$ as a simple stationary unit-intensity point process
  $\xi = \sum_{j \in \mathbb{Z}} \delta_{j + U + q_j}$ with $U \sim \mathrm{Unif}[0,1)$
  independent of the $\mathbb{Z}$-stationary sequence $(q_j)$, almost-sure strict ordering
  $1 + q_{j+1} - q_j > 0$, stationary matching $j + U \mapsto j + U + q_j$, and uniform
  second-moment, exponential-tail, and MGF bounds.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2609_28503

/-! ### 1. Weak-Limit Law, Independence, and Tail Transfer Helpers -/

private lemma tendsto_integral_bcf_of_ae_tendsto {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Y_seq : ℕ → Ω → X} {Y : Ω → X}
    (hY_seq : ∀ k, Measurable (Y_seq k)) (hY : Measurable Y)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y_seq k ω) atTop (𝓝 (Y ω)))
    (f : BoundedContinuousFunction X ℝ) :
    Tendsto (fun k ↦ ∫ x, f x ∂(P.map (Y_seq k))) atTop (𝓝 (∫ x, f x ∂(P.map Y))) := by
  have heq_seq (k : ℕ) : ∫ x, f x ∂(P.map (Y_seq k)) = ∫ ω, f (Y_seq k ω) ∂P :=
    integral_map (hY_seq k).aemeasurable f.continuous.aestronglyMeasurable
  have heq : ∫ x, f x ∂(P.map Y) = ∫ ω, f (Y ω) ∂P :=
    integral_map hY.aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [heq_seq, heq]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun k ↦ (f.continuous.measurable.comp (hY_seq k)).aestronglyMeasurable) (integrable_const _)
    (fun k ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (Y_seq k ω))
    (hlim.mono fun ω hω ↦ (f.continuous.tendsto (Y ω)).comp hω)

private lemma eq_of_forall_integral_bcf_eq {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [HasOuterApproxClosed X] [BorelSpace X] {μ₁ μ₂ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ f : BoundedContinuousFunction X ℝ, ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) : μ₁ = μ₂ :=
  congrArg FiniteMeasure.toMeasure
    (FiniteMeasure.ext_of_forall_integral_eq (μ := ⟨μ₁, inferInstance⟩)
      (ν := ⟨μ₂, inferInstance⟩) h)

private lemma eq_of_ae_tendsto_of_map_eq {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [TopologicalSpace X] [MeasurableSpace X]
    [HasOuterApproxClosed X] [BorelSpace X] {Y_seq : ℕ → Ω → X} {Y : Ω → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hY_seq : ∀ k, Measurable (Y_seq k)) (hY : Measurable Y)
    (hmap : ∀ k, P.map (Y_seq k) = μ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y_seq k ω) atTop (𝓝 (Y ω))) : P.map Y = μ := by
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  exact eq_of_forall_integral_bcf_eq fun f ↦ tendsto_nhds_unique
    (tendsto_integral_bcf_of_ae_tendsto hY_seq hY hlim f)
    (by simpa only [hmap] using tendsto_const_nhds)

private lemma map_eq_map_of_ae_tendsto {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [TopologicalSpace X] [MeasurableSpace X]
    [HasOuterApproxClosed X] [BorelSpace X] {Y_seq Z_seq : ℕ → Ω → X} {Y Z : Ω → X}
    (hY_seq : ∀ k, Measurable (Y_seq k)) (hZ_seq : ∀ k, Measurable (Z_seq k))
    (hY : Measurable Y) (hZ : Measurable Z)
    (hmap : ∀ k, P.map (Y_seq k) = P.map (Z_seq k))
    (hlimY : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y_seq k ω) atTop (𝓝 (Y ω)))
    (hlimZ : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z_seq k ω) atTop (𝓝 (Z ω))) : P.map Y = P.map Z := by
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  exact eq_of_forall_integral_bcf_eq fun f ↦ tendsto_nhds_unique
    (tendsto_integral_bcf_of_ae_tendsto hY_seq hY hlimY f)
    (by simpa only [hmap] using tendsto_integral_bcf_of_ae_tendsto hZ_seq hZ hlimZ f)

private lemma indepFun_of_ae_tendsto_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U_seq : ℕ → Ω → ℝ} {Q_seq : ℕ → Ω → (ℤ → ℝ)}
    {U : Ω → ℝ} {Q : Ω → (ℤ → ℝ)} (hU_seq : ∀ k, Measurable (U_seq k))
    (hQ_seq : ∀ k, Measurable (Q_seq k)) (hU : Measurable U) (hQ : Measurable Q)
    (hU_law_seq : ∀ k, P.map (U_seq k) = uniformUnit) (hU_law : P.map U = uniformUnit)
    (hindep_seq : ∀ k, IndepFun (U_seq k) (Q_seq k) P)
    (hU_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ U_seq k ω) atTop (𝓝 (U ω)))
    (hQ_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Q_seq k ω) atTop (𝓝 (Q ω))) :
    IndepFun U Q P := by
  have _ := isProbabilityMeasure_uniformUnit
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (U ω, Q ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hU.prodMk hQ).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hQ.aemeasurable, hU_law]
  refine eq_of_forall_integral_bcf_eq fun f ↦ ?_
  have hprod_eq (k : ℕ) : ∫ p, f p ∂(P.map fun ω ↦ (U_seq k ω, Q_seq k ω)) =
      ∫ u, (∫ ω, f (u, Q_seq k ω) ∂P) ∂uniformUnit := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hU_seq k).aemeasurable
      (hQ_seq k).aemeasurable).mp (hindep_seq k), hU_law_seq k,
      integral_prod f (f.integrable _)]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ integral_map (hQ_seq k).aemeasurable
      (f.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  have hlim_lhs : Tendsto (fun k ↦ ∫ p, f p ∂(P.map fun ω ↦ (U_seq k ω, Q_seq k ω)))
      atTop (𝓝 (∫ p, f p ∂(P.map fun ω ↦ (U ω, Q ω)))) :=
    tendsto_integral_bcf_of_ae_tendsto (fun k ↦ (hU_seq k).prodMk (hQ_seq k))
      (hU.prodMk hQ) (hU_lim.and hQ_lim |>.mono fun _ ⟨h1, h2⟩ ↦ h1.prodMk_nhds h2) f
  have hlim_rhs : Tendsto (fun k ↦ ∫ u, (∫ ω, f (u, Q_seq k ω) ∂P) ∂uniformUnit)
      atTop (𝓝 (∫ p, f p ∂(uniformUnit.prod (P.map Q)))) := by
    have hinner (u : ℝ) : Tendsto (fun k ↦ ∫ ω, f (u, Q_seq k ω) ∂P) atTop
        (𝓝 (∫ ω, f (u, Q ω) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun k ↦ (f.continuous.comp (continuous_const.prodMk continuous_id) |>.measurable.comp
          (hQ_seq k)).aestronglyMeasurable) (integrable_const _)
        (fun k ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (u, Q_seq k ω))
        (hQ_lim.mono fun ω hω ↦
          ((f.continuous.comp (continuous_const.prodMk continuous_id)).tendsto (Q ω)).comp hω)
    have houter : Tendsto (fun k ↦ ∫ u, (∫ ω, f (u, Q_seq k ω) ∂P) ∂uniformUnit) atTop
        (𝓝 (∫ u, (∫ ω, f (u, Q ω) ∂P) ∂uniformUnit)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun k ↦ (StronglyMeasurable.integral_prod_right'
          ((f.continuous.measurable.comp
            (measurable_id.prodMap (hQ_seq k))).stronglyMeasurable)).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ Eventually.of_forall fun u ↦
          (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖f‖)
            (Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (u, Q_seq k ω))).trans_eq (by simp)))
        (Eventually.of_forall hinner)
    refine houter.trans_eq (congrArg 𝓝 ?_)
    rw [integral_prod f (f.integrable _)]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ (integral_map (μ := P)
      (f := fun y : ℤ → ℝ ↦ f (u, y)) hQ.aemeasurable
      (f.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).symm)
  simp_rw [hprod_eq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma integrable_and_integral_exp_abs_le_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X_seq : ℕ → Ω → ℝ} {X : Ω → ℝ}
    (hX_seq : ∀ k, Measurable (X_seq k)) (hX : Measurable X)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ X_seq k ω) atTop (𝓝 (X ω)))
    {c C : ℝ} (hC : 0 ≤ C)
    (hint_seq : ∀ k, Integrable (fun ω ↦ Real.exp (c * |X_seq k ω|)) P)
    (hbd_seq : ∀ k, ∫ ω, Real.exp (c * |X_seq k ω|) ∂P ≤ C) :
    Integrable (fun ω ↦ Real.exp (c * |X ω|)) P ∧ ∫ ω, Real.exp (c * |X ω|) ∂P ≤ C := by
  let g_seq (k : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c * |X_seq k ω|))
  let g (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c * |X ω|))
  have hg_seq_meas (k : ℕ) : Measurable (g_seq k) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).measurable.comp (hX_seq k))
  have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (Real.exp (c * |x|)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have hfatou : ∫⁻ ω, g ω ∂P ≤ liminf (fun k ↦ ∫⁻ ω, g_seq k ω ∂P) atTop := by
    rw [lintegral_congr_ae (hlim.mono fun ω hω ↦ (((hcont.tendsto (X ω)).comp hω).liminf_eq).symm)]
    exact lintegral_liminf_le hg_seq_meas
  have hlin_bd : ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal C :=
    hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_seq k)
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbd_seq k)).frequently)
  have hint : Integrable (fun ω ↦ Real.exp (c * |X ω|)) P :=
    ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_abs) |>.measurable.comp
      hX).aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, g, Real.eNorm_of_nonneg (Real.exp_nonneg _)] using
        hlin_bd.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
    hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_bd).trans_eq (ENNReal.toReal_ofReal hC)

private lemma prob_abs_gt_le_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X_seq : ℕ → Ω → ℝ} {X : Ω → ℝ}
    (hX_seq : ∀ k, Measurable (X_seq k)) (hX : Measurable X)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ X_seq k ω) atTop (𝓝 (X ω)))
    {t B : ℝ} (hB : 0 ≤ B) (hbd_seq : ∀ k, P.real {ω | t < |X_seq k ω|} ≤ B) :
    P.real {ω | t < |X ω|} ≤ B := by
  let S_seq (k : ℕ) : Set Ω := {ω | t < |X_seq k ω|}
  let S : Set Ω := {ω | t < |X ω|}
  have hS_seq (k : ℕ) : MeasurableSet (S_seq k) :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.preimage (hX_seq k)
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.preimage hX
  have hae : S.indicator (1 : Ω → ℝ≥0∞) ≤ᵐ[P]
      fun ω ↦ liminf (fun k ↦ (S_seq k).indicator (1 : Ω → ℝ≥0∞) ω) atTop := by
    filter_upwards [hlim] with ω hω
    by_cases hx : ω ∈ S
    · rw [indicator_of_mem hx, liminf_congr ((((continuous_abs.tendsto (X ω)).comp hω).eventually
        (lt_mem_nhds hx)).mono fun _ hk ↦ indicator_of_mem hk _), liminf_const]
    · rw [indicator_of_notMem hx]; exact bot_le
  have hfatou : P S ≤ liminf (fun k ↦ P (S_seq k)) atTop := by
    rw [← lintegral_indicator_one hS]
    refine (lintegral_mono_ae hae).trans ((lintegral_liminf_le fun k ↦
      measurable_one.indicator (hS_seq k)).trans_eq ?_)
    simp_rw [lintegral_indicator_one (hS_seq _)]
  have hP_le : P S ≤ ENNReal.ofReal B :=
    hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (hbd_seq k)).frequently)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq (ENNReal.toReal_ofReal hB)

/-! ### 2. Almost-Sure Strict Ordering of Limiting Gaps -/

private lemma ae_pos_gap_of_tendsto_unrooted {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β)
    {N_seq : ℕ → ℕ} (hN2 : ∀ k, 2 ≤ N_seq k) {q_seq : ℕ → ℤ → ℝ → ℝ} {q : ℤ → ℝ → ℝ}
    (hq_seq : ∀ k j, Measurable (q_seq k j)) (hq : ∀ j, Measurable (q j))
    (hlaw_q : ∀ k, (volume.restrict (Ico (0 : ℝ) 1)).map (fun ω j ↦ q_seq k j ω) =
      (unrootingLaw a β (N_seq k)).map (unrootedDisp (N_seq k)))
    (hq_lim : ∀ᵐ ω ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ j : ℤ, Tendsto (fun k ↦ q_seq k j ω) atTop (𝓝 (q j ω))) :
    ∀ᵐ ω ∂(volume.restrict (Ico (0 : ℝ) 1)), ∀ j : ℤ, 0 < 1 + q (j + 1) ω - q j ω := by
  let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P₀ :=
    ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one
  refine ae_all_iff.mpr fun j ↦ ?_
  let G_seq (k : ℕ) (ω : ℝ) : ℝ := 1 + q_seq k (j + 1) ω - q_seq k j ω
  let G (ω : ℝ) : ℝ := 1 + q (j + 1) ω - q j ω
  have hG_seq_meas (k : ℕ) : Measurable (G_seq k) :=
    (measurable_const.add (hq_seq k (j + 1))).sub (hq_seq k j)
  have hG_meas : Measurable G := (measurable_const.add (hq (j + 1))).sub (hq j)
  let gapMap : (ℤ → ℝ) → ℝ := fun f ↦ 1 + f (j + 1) - f j
  have hgapMap_meas : Measurable gapMap :=
    (measurable_const.add (measurable_pi_apply (j + 1))).sub (measurable_pi_apply j)
  have hG_law (k : ℕ) : P₀.map (G_seq k) = (palmLaw a β (N_seq k)).map
      (fun y ↦ cyclicGap (N_seq k) y ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (hN2 k)⟩) := by
    rw [show P₀.map (G_seq k) = (P₀.map fun ω i ↦ q_seq k i ω).map gapMap from
      (Measure.map_map hgapMap_meas (Measurable.of_eval (hq_seq k))).symm,
      hlaw_q k, Measure.map_map hgapMap_meas (measurable_unrootedDisp (N_seq k))]
    exact (identDistrib_unrootedGap_cyclicGap_zero ha0 β (Nat.le_of_succ_le (hN2 k)) j).map_eq
  have hlc (k : ℕ) : MeasureTheory.IsLogConcaveMeasure (P₀.map (G_seq k)) := by
    rw [hG_law k]
    have h0 : (0 : ℕ) < N_seq k := Nat.lt_of_lt_of_le Nat.zero_lt_two (hN2 k)
    rw [show (fun y ↦ cyclicGap (N_seq k) y ⟨0, h0⟩) =
        fun y ↦ cyclicArcSum (N_seq k) y ⟨0, h0⟩ 1 from funext fun _ ↦ by simp]
    exact isLogConcaveMeasure_palmLaw_map_cyclicArcSum ha0 ha1 hβ.le ⟨0, h0⟩ le_rfl (hN2 k)
  have hnonneg (k : ℕ) : (P₀.map (G_seq k)) (Iio 0) = 0 := by
    have h0 : (0 : ℕ) < N_seq k := Nat.lt_of_lt_of_le Nat.zero_lt_two (hN2 k)
    rw [hG_law k, Measure.map_apply (continuous_cyclicGap (N_seq k) ⟨0, h0⟩).measurable
      measurableSet_Iio]
    have hae_pos : ∀ᵐ y ∂(palmLaw a β (N_seq k)), y ∈ anchoredChamber (N_seq k) :=
      palmLaw_def a β (N_seq k) ▸ withDensity_absolutelyContinuous _ _
        (ae_restrict_mem (measurableSet_anchoredChamber (Nat.le_of_succ_le (hN2 k))))
    exact measure_mono_null (t := {y | y ∉ anchoredChamber (N_seq k)}) (fun y hy hch ↦
      (mem_Iio.mp hy).not_gt ((mem_anchoredChamber_iff_cyclicGap_pos
        (Nat.le_of_succ_le (hN2 k))).mp hch ⟨0, h0⟩)) (ae_iff.mp hae_pos)
  have hmean (k : ℕ) : ∫ x, x ∂(P₀.map (G_seq k)) = 1 := by
    have h0 : (0 : ℕ) < N_seq k := Nat.lt_of_lt_of_le Nat.zero_lt_two (hN2 k)
    rw [hG_law k, integral_map (f := fun x : ℝ ↦ x)
      (continuous_cyclicGap (N_seq k) ⟨0, h0⟩).measurable.aemeasurable aestronglyMeasurable_id]
    simpa only [cyclicArcSum_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero,
      add_zero, Nat.mod_eq_of_lt h0, Finset.sum_singleton, Nat.cast_one] using
      integral_cyclicArcSum_palmLaw ha0 ha1 hβ.le ⟨0, h0⟩ le_rfl (Nat.le_of_succ_le (hN2 k))
  have hsecond (k : ℕ) : ∫ x, x ^ 2 ∂(P₀.map (G_seq k)) ≤ 2 := by
    have h0 : (0 : ℕ) < N_seq k := Nat.lt_of_lt_of_le Nat.zero_lt_two (hN2 k)
    rw [hG_law k, integral_map (continuous_cyclicGap (N_seq k) ⟨0, h0⟩).measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable]
    simpa only [cyclicArcSum_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero,
      add_zero, Nat.mod_eq_of_lt h0, Finset.sum_singleton, Nat.cast_one, one_pow, mul_one] using
      integral_sq_cyclicArcSum_palmLaw_le ha0 ha1 hβ.le ⟨0, h0⟩ le_rfl (Nat.le_of_succ_le (hN2 k))
  have hprobG : IsProbabilityMeasure (P₀.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG_meas.aemeasurable).mpr inferInstance
  have hIoi := (weakLimit_logConcave_no_atom_zero hlc hnonneg hmean hsecond hprobG fun f ↦
    tendsto_integral_bcf_of_ae_tendsto hG_seq_meas hG_meas
      (hq_lim.mono fun _ hω ↦ (tendsto_const_nhds.add (hω (j + 1))).sub (hω j)) f).2
  rw [Measure.map_apply hG_meas measurableSet_Ioi] at hIoi
  exact ae_iff.mpr (by
    rw [show {ω | ¬ 0 < G ω} = (G ⁻¹' Ioi 0)ᶜ from by ext; simp,
      prob_compl_eq_zero_iff (hG_meas measurableSet_Ioi)]
    exact hIoi)

/-! ### 3. Remote-Label Cutoff Tail and `CountingMeasure ℝ` Identification -/

private def ratTentCc (p q : ℚ) (n : ℕ) : C_c(ℝ, ℝ) where
  toFun x := max 0 (min 1 ((n + 1 : ℝ) * min (x - (p : ℝ)) ((q : ℝ) - x)))
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (p : ℝ)) (b := (q : ℝ))) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have hmin : min (x - (p : ℝ)) ((q : ℝ) - x) ≤ 0 :=
      hnot.elim (fun h1 ↦ (min_le_left _ _).trans (by linarith))
        (fun h2 ↦ (min_le_right _ _).trans (by linarith))
    exact hx (max_eq_left ((min_le_right _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin)))

private lemma ratTentCc_monotone (p q : ℚ) {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    ratTentCc p q m x ≤ ratTentCc p q n x := by
  dsimp [ratTentCc]
  rcases le_total (min (x - (p : ℝ)) ((q : ℝ) - x)) 0 with h | h
  · rw [max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)),
      max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))]
  · exact max_le_max_left 0 (min_le_min_left 1
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m + 1 ≤ n + 1)) h))

private lemma iSup_ofReal_ratTentCc (p q : ℚ) (x : ℝ) :
    (⨆ n : ℕ, ENNReal.ofReal (ratTentCc p q n x)) = (Ioo (p : ℝ) (q : ℝ)).indicator 1 x := by
  by_cases hx : x ∈ Ioo (p : ℝ) (q : ℝ)
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hmin_pos : 0 < min (x - (p : ℝ)) ((q : ℝ) - x) :=
      lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / min (x - (p : ℝ)) ((q : ℝ) - x))
    refine le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_one.mpr
      (max_le zero_le_one (min_le_left _ _))) (le_iSup_of_le N ?_)
    have h1 := (div_le_iff₀ hmin_pos).mp hN
    have hmul : 1 ≤ (N + 1 : ℝ) * min (x - (p : ℝ)) ((q : ℝ) - x) := by nlinarith
    have hval : ratTentCc p q N x = 1 := by
      dsimp [ratTentCc]; rw [min_eq_left hmul, max_eq_right zero_le_one]
    rw [hval, ENNReal.ofReal_one]
  · rw [indicator_of_notMem hx]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    have hzero (n : ℕ) : ratTentCc p q n x = 0 :=
      max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (hx.elim (fun h1 ↦ (min_le_left _ _).trans (by linarith))
          (fun h2 ↦ (min_le_right _ _).trans (by linarith)))))
    simp [hzero]

private lemma countingMeasure_eq_of_forall_integral_ratTentCc {η₁ η₂ : CountingMeasure ℝ}
    (h : ∀ (p q : ℚ) (n : ℕ), ∫ x, ratTentCc p q n x ∂(η₁ : Measure ℝ) =
      ∫ x, ratTentCc p q n x ∂(η₂ : Measure ℝ)) : η₁ = η₂ := by
  refine CountingMeasure.toMeasure_injective ?_
  have hIoo (p q : ℚ) : (η₁ : Measure ℝ) (Ioo (p : ℝ) (q : ℝ)) =
      (η₂ : Measure ℝ) (Ioo (p : ℝ) (q : ℝ)) := by
    have hsup (η : CountingMeasure ℝ) : (η : Measure ℝ) (Ioo (p : ℝ) (q : ℝ)) =
        ⨆ n : ℕ, ENNReal.ofReal (∫ x, ratTentCc p q n x ∂(η : Measure ℝ)) := by
      rw [← lintegral_indicator_one measurableSet_Ioo, show (Ioo (p : ℝ) (q : ℝ)).indicator
          (1 : ℝ → ℝ≥0∞) = fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (ratTentCc p q n x) from
        funext fun x ↦ (iSup_ofReal_ratTentCc p q x).symm,
        lintegral_iSup (f := fun n x ↦ ENNReal.ofReal (ratTentCc p q n x))
          (fun n ↦ ENNReal.measurable_ofReal.comp (ratTentCc p q n).continuous.measurable)
          (fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (ratTentCc_monotone p q hmn x))]
      exact iSup_congr fun n ↦ (ofReal_integral_eq_lintegral_ofReal (ratTentCc p q n).integrable
        (Eventually.of_forall fun _ ↦ le_max_left _ _)).symm
    rw [hsup η₁, hsup η₂]; exact iSup_congr fun n ↦ congrArg ENNReal.ofReal (h p q n)
  let C : Set (Set ℝ) := ⋃ (p : ℚ) (q : ℚ) (_ : p < q), {Ioo (p : ℝ) (q : ℝ)}
  have hpi : IsPiSystem C := by
    rintro _ hA _ hB hne
    rcases mem_iUnion.mp hA with ⟨p₁, hp₁⟩; rcases mem_iUnion.mp hp₁ with ⟨q₁, hq₁⟩
    rcases mem_iUnion.mp hq₁ with ⟨_, rfl⟩; rcases mem_iUnion.mp hB with ⟨p₂, hp₂⟩
    rcases mem_iUnion.mp hp₂ with ⟨q₂, hq₂⟩; rcases mem_iUnion.mp hq₂ with ⟨_, rfl⟩
    rw [Ioo_inter_Ioo] at hne ⊢
    rcases lt_or_ge (max p₁ p₂) (min q₁ q₂) with hlt | hge
    · exact mem_iUnion.mpr ⟨max p₁ p₂, mem_iUnion.mpr ⟨min q₁ q₂, mem_iUnion.mpr ⟨hlt, by simp⟩⟩⟩
    · have hge' : min (q₁ : ℝ) (q₂ : ℝ) ≤ max (p₁ : ℝ) (p₂ : ℝ) := by exact_mod_cast hge
      exact absurd (Ioo_eq_empty hge'.not_gt) hne.ne_empty
  let B : ℕ → Set ℝ := fun n ↦ Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)
  have hB_mem (n : ℕ) : B n ∈ C :=
    mem_iUnion.mpr ⟨-((n + 1 : ℕ) : ℚ), mem_iUnion.mpr ⟨((n + 1 : ℕ) : ℚ), mem_iUnion.mpr
      ⟨by exact_mod_cast (by omega : -((n + 1 : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ)), by simp [B]⟩⟩⟩
  have hB_cover : ⋃ n : ℕ, B n = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, B, mem_Ioo]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    refine ⟨n, ?_, ?_⟩ <;> push_cast <;> linarith [neg_abs_le x, le_abs_self x]
  refine Measure.ext_of_generateFrom_of_iUnion C B (by
    rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Ioo_rat]) hpi
    hB_cover hB_mem (fun _ ↦
      ((measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne) fun A hA ↦ by
    rcases mem_iUnion.mp hA with ⟨p, hp⟩; rcases mem_iUnion.mp hp with ⟨q, hq⟩
    rcases mem_iUnion.mp hq with ⟨_, rfl⟩; exact hIoo p q

private lemma measurable_matchingMeasure :
    Measurable (matchingMeasure : (ℤ → ℝ) → CountingMeasure ℝ) := by
  rw [show (matchingMeasure : (ℤ → ℝ) → CountingMeasure ℝ) = CountingMeasure.ofMeasure ∘
      fun y : ℤ → ℝ ↦ Measure.sum fun j : ℤ ↦ Measure.dirac (y j) from
    funext fun y ↦ by rw [Function.comp_apply, matchingMeasure_def]]
  exact CountingMeasure.measurable_ofMeasure.comp TauCeti.MeasureTheory.measurable_sum_dirac

private lemma integral_matchingMeasure_cc {y : ℤ → ℝ}
    (hy : Tendsto (fun j : ℤ ↦ |y j|) cofinite atTop) (f : C_c(ℝ, ℝ)) :
    ∫ x, f x ∂(matchingMeasure y : Measure ℝ) = ∑' j : ℤ, f (y j) := by
  simpa [matchingMeasure_toMeasure hy] using integral_sum_dirac
    (c := fun _ ↦ (1 : ℝ≥0∞)) (x := y) (f := (f : ℝ → ℝ)) fun _ ↦ by simp

private lemma summable_cc_comp_of_tendsto_abs {y : ℤ → ℝ}
    (hy : Tendsto (fun j : ℤ ↦ |y j|) cofinite atTop) (f : C_c(ℝ, ℝ)) :
    Summable fun j : ℤ ↦ f (y j) := by
  obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isBounded.subset_ball (0 : ℝ)
  have hfin := finite_labelSet_of_tendsto_abs hy (Metric.isBounded_ball (x := (0 : ℝ)) (r := R₀))
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hj (hfin.mem_toFinset.mpr (hR₀ hm))

private lemma remote_label_lintegral_tail_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {K : ℝ} (hK : 0 ≤ K) {U : ℝ → ℝ} (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Ico (0 : ℝ) 1)
    {q : ℤ → ℝ → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) P)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂P ≤ K) (R M : ℕ) (hM : 2 * R + 2 ≤ M) :
    ∫⁻ ω, (∑' j : ℤ, if (M : ℤ) < |j| then
        (Icc (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + U ω + q j ω) else 0) ∂P ≤
      ENNReal.ofReal (8 * K * (M : ℝ) ^ (-1 : ℝ)) := by
  have hM1 : 1 ≤ M := by omega
  have hterm (j : ℤ) :
      ∫⁻ ω, (if (M : ℤ) < |j| then
        (Icc (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + U ω + q j ω) else 0) ∂P ≤
      ENNReal.ofReal (4 * K * (if (M : ℤ) < |j| then |(j : ℝ)| ^ (-2 : ℝ) else 0)) := by
    by_cases hj : (M : ℤ) < |j|
    · simp only [hj, ↓reduceIte]
      have hj_real : (M : ℝ) + 1 ≤ |(j : ℝ)| := by
        have h1 : ((M + 1 : ℕ) : ℝ) ≤ |(j : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast (by omega : (M + 1 : ℤ) ≤ |j|)
        push_cast at h1; exact h1
      have hj_pos : 0 < |(j : ℝ)| := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      have hhalf : |(j : ℝ)| / 2 ≤ |(j : ℝ)| - (R : ℝ) - 1 := by
        have : (2 * (R : ℝ) + 2) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      have hsub : {ω | (j : ℝ) + U ω + q j ω ∈ Icc (-(R : ℝ)) (R : ℝ)} ⊆
          {ω | (|(j : ℝ)| / 2) ^ 2 ≤ (q j ω) ^ 2} := fun ω hω ↦ by
        rw [mem_ofPred_eq, mem_Icc, ← abs_le] at hω
        have h1 := abs_sub_abs_le_abs_sub ((j : ℝ) + U ω) (-q j ω)
        have h2 := abs_sub_abs_le_abs_sub (j : ℝ) (-U ω)
        rw [abs_neg, sub_neg_eq_add] at h1 h2
        have hU1 : |U ω| ≤ 1 := abs_le.mpr ⟨by linarith [(hU_mem ω).1], (hU_mem ω).2.le⟩
        have hq_ge : |(j : ℝ)| / 2 ≤ |q j ω| := by linarith
        exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hq_ge |>.trans_eq (sq_abs _)
      have hlind : ∫⁻ ω, (Icc (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ≥0∞)
          ((j : ℝ) + U ω + q j ω) ∂P =
          P {ω | (j : ℝ) + U ω + q j ω ∈ Icc (-(R : ℝ)) (R : ℝ)} := by
        have hm : Measurable fun ω ↦ (j : ℝ) + U ω + q j ω := (measurable_const.add hU).add (hq j)
        rw [← lintegral_map (measurable_one.indicator measurableSet_Icc) hm,
          lintegral_indicator_one measurableSet_Icc, Measure.map_apply hm measurableSet_Icc]
        rfl
      rw [hlind]
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (hq_sq j) ((|(j : ℝ)| / 2) ^ 2)
      have hreal_le : P.real {ω | (|(j : ℝ)| / 2) ^ 2 ≤ (q j ω) ^ 2} ≤
          4 * K * |(j : ℝ)| ^ (-2 : ℝ) := by
        have h1 : P.real {ω | (|(j : ℝ)| / 2) ^ 2 ≤ (q j ω) ^ 2} ≤
            K / (|(j : ℝ)| / 2) ^ 2 := (le_div_iff₀' (by positivity)).mpr (hmarkov.trans (hq_bd j))
        refine h1.trans_eq ?_
        rw [Real.rpow_neg hj_pos.le, Real.rpow_two]
        field_simp [hj_pos.ne']; ring
      have hmono : P {ω | (j : ℝ) + U ω + q j ω ∈ Icc (-(R : ℝ)) (R : ℝ)} ≤
          ENNReal.ofReal (P.real {ω | (|(j : ℝ)| / 2) ^ 2 ≤ (q j ω) ^ 2}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact measure_mono hsub
      exact hmono.trans (ENNReal.ofReal_le_ofReal hreal_le)
    · simp [hj]
  rw [lintegral_tsum fun j ↦ by
    by_cases hj : (M : ℤ) < |j|
    · simp only [hj, ↓reduceIte]
      exact (measurable_one.indicator measurableSet_Icc).comp
        ((measurable_const.add hU).add (hq j)) |>.aemeasurable
    · simp [hj]]
  refine (tsum_le_tsum hterm).trans ?_
  have hsum := (summable_int_tail_rpow_neg one_lt_two M).mul_left (4 * K)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by split_ifs <;> positivity) hsum]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left]
  have hle := tsum_int_tail_rpow_neg_le one_lt_two hM1
  simp only [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs] at hle ⊢
  norm_num at hle
  nlinarith

private lemma ae_eq_matchingMeasure_of_tendsto {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β)
    {N_seq : ℕ → ℕ} (hN2 : ∀ k, 2 ≤ N_seq k)
    {U_seq : ℕ → ℝ → ℝ} {q_seq : ℕ → ℤ → ℝ → ℝ} {ξ_seq : ℕ → ℝ → CountingMeasure ℝ}
    {U : ℝ → ℝ} {q : ℤ → ℝ → ℝ} {ξ : ℝ → CountingMeasure ℝ}
    (hU_seq : ∀ k, Measurable (U_seq k)) (hU_seq_mem : ∀ k ω, U_seq k ω ∈ Ico (0 : ℝ) 1)
    (hq_seq : ∀ k j, Measurable (q_seq k j)) (hξ_seq : ∀ k, Measurable (ξ_seq k))
    (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Ico (0 : ℝ) 1)
    (hq : ∀ j, Measurable (q j))
    (hjoint : ∀ k, (volume.restrict (Ico (0 : ℝ) 1)).map
      (fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω)) =
      (jointUnrootedLaw a β ha0 (Nat.le_of_succ_le (hN2 k)) :
        Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ)))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) (volume.restrict (Ico (0 : ℝ) 1)))
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂(volume.restrict (Ico (0 : ℝ) 1)) ≤ constC a / β)
    (hU_lim : ∀ᵐ ω ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun k ↦ U_seq k ω) atTop (𝓝 (U ω)))
    (hq_lim : ∀ᵐ ω ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ j : ℤ, Tendsto (fun k ↦ q_seq k j ω) atTop (𝓝 (q j ω)))
    (hξ_lim : ∀ᵐ ω ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun k ↦ ξ_seq k ω) atTop (𝓝 (ξ ω))) :
    ξ =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      fun ω ↦ matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω) := by
  let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P₀ :=
    ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one
  have _ := isProbabilityMeasure_uniformUnit
  set K : ℝ := constC a / β
  have hK : 0 ≤ K := (div_pos (constC_pos ha0 ha1) hβ).le
  let proj_q (j : ℤ) (p : ℝ × (ℤ → ℝ) × CountingMeasure ℝ) : ℝ := p.2.1 j
  have hproj_q (j : ℤ) : Measurable (proj_q j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hm_joint (k : ℕ) :
      Measurable fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω) :=
    (hU_seq k).prodMk ((Measurable.of_eval (hq_seq k)).prodMk (hξ_seq k))
  have hm_unroot (k : ℕ) : Measurable fun z ↦
      (unrootedPhase z, unrootedDisp (N_seq k) z, unrootedMeasure (N_seq k) z) :=
    (measurable_unrootedPhase (N_seq k)).prodMk ((measurable_unrootedDisp (N_seq k)).prodMk
      (measurable_unrootedMeasure (Nat.le_of_succ_le (hN2 k))))
  have hq_seq_law (k : ℕ) (j : ℤ) : P₀.map (q_seq k j) =
      (unrootingLaw a β (N_seq k)).map (fun z ↦ unrootedDisp (N_seq k) z j) := by
    rw [show P₀.map (q_seq k j) = (P₀.map fun ω ↦ (U_seq k ω, fun i ↦ q_seq k i ω,
        ξ_seq k ω)).map (proj_q j) from (Measure.map_map (hproj_q j) (hm_joint k)).symm,
      hjoint k, toMeasure_jointUnrootedLaw, Measure.map_map (hproj_q j) (hm_unroot k)]
    rfl
  have hξ_seq_eq (k : ℕ) :
      ξ_seq k =ᵐ[P₀] fun ω ↦ matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U_seq k ω + q_seq k j ω) := by
    let S : Set (ℝ × (ℤ → ℝ) × CountingMeasure ℝ) :=
      {p | p.2.2 = matchingMeasure (fun j : ℤ ↦ (j : ℝ) + p.1 + p.2.1 j)}
    have hS : MeasurableSet S := measurableSet_eq_fun (measurable_snd.comp measurable_snd)
      (measurable_matchingMeasure.comp (measurable_pi_iff.mpr fun j ↦
        (measurable_const.add measurable_fst).add (hproj_q j)))
    refine ae_iff.mpr ?_
    rw [show {ω | ¬ ξ_seq k ω = matchingMeasure (fun j ↦ (j : ℝ) + U_seq k ω + q_seq k j ω)} =
      (fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω)) ⁻¹' Sᶜ from rfl,
      ← Measure.map_apply (hm_joint k) hS.compl, hjoint k, toMeasure_jointUnrootedLaw,
      Measure.map_apply (hm_unroot k) hS.compl]
    have hemp : ((fun z ↦ (unrootedPhase z, unrootedDisp (N_seq k) z,
        unrootedMeasure (N_seq k) z)) ⁻¹' Sᶜ) = ∅ := by
      ext z; simp only [mem_preimage, mem_compl_iff, S, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_not]
      rw [show (fun j : ℤ ↦ (j : ℝ) + unrootedPhase z + unrootedDisp (N_seq k) z j) =
        unrootedPos (N_seq k) z from funext fun j ↦ (unrootedPos_def (N_seq k) z j).symm]
      exact unrootedMeasure_eq_matchingMeasure (Nat.le_of_succ_le (hN2 k)) z
    rw [hemp, measure_empty]
  have hq_seq_sq (k : ℕ) (j : ℤ) : Integrable (fun ω ↦ (q_seq k j ω) ^ 2) P₀ ∧
      ∫ ω, (q_seq k j ω) ^ 2 ∂P₀ ≤ K :=
    ⟨(integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (hq_seq k j).aemeasurable).mp (by
        rw [hq_seq_law k j, integrable_map_measure (continuous_pow 2).aestronglyMeasurable
          (measurable_unrootedDisp_eval (N_seq k) j).aemeasurable]
        exact integrable_continuous_comp_unrootedDisp ha0 β
          (Nat.le_of_succ_le (hN2 k)) j (continuous_pow 2)),
     by rw [← integral_map (hq_seq k j).aemeasurable (continuous_pow 2).aestronglyMeasurable,
          hq_seq_law k j, integral_map (measurable_unrootedDisp_eval (N_seq k) j).aemeasurable
            (continuous_pow 2).aestronglyMeasurable]
        exact integral_sq_unrootedDisp_unrootingLaw_le ha0 ha1 hβ (hN2 k) j⟩
  have hy_seq_abs (k : ℕ) : ∀ᵐ ω ∂P₀,
      Tendsto (fun j : ℤ ↦ |(j : ℝ) + U_seq k ω + q_seq k j ω|) cofinite atTop := by
    let S : Set (ℝ × (ℤ → ℝ) × CountingMeasure ℝ) :=
      {p | Tendsto (fun j : ℤ ↦ |(j : ℝ) + p.1 + p.2.1 j|) cofinite atTop}
    have hS : MeasurableSet S := by
      have hS_eq : S = ⋂ N : ℕ, ⋃ M : ℕ, ⋂ (j : ℤ) (_ : (M : ℤ) < |j|),
          {p : ℝ × (ℤ → ℝ) × CountingMeasure ℝ | (N : ℝ) ≤ |(j : ℝ) + p.1 + p.2.1 j|} := by
        ext p; simp only [S, mem_ofPred_eq, tendsto_atTop, eventually_cofinite, mem_iInter,
          mem_iUnion]
        refine ⟨fun h N ↦ ?_, fun h b ↦ ?_⟩
        · obtain ⟨M, hM⟩ := exists_nat_ge ((h (N : ℝ)).toFinset.sup Int.natAbs)
          refine ⟨M, fun j hj ↦ by_contra fun hnot ↦ hj.not_ge ?_⟩
          rw [Int.abs_eq_natAbs]
          exact (Int.ofNat_le.mpr (Finset.le_sup ((h (N : ℝ)).mem_toFinset.mpr hnot))).trans
            (by exact_mod_cast hM)
        · obtain ⟨N, hN⟩ := exists_nat_ge b; obtain ⟨M, hM⟩ := h N
          refine (Finset.Icc (-(M : ℤ)) (M : ℤ)).finite_toSet.subset fun j hj ↦ ?_
          rw [Finset.mem_coe, Finset.mem_Icc, ← abs_le]
          exact by_contra fun hnot ↦ hj (hN.trans (hM j (not_le.mp hnot)))
      rw [hS_eq]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((measurable_const.add measurable_fst).add (hproj_q j)))
    refine ae_iff.mpr ?_
    rw [show {ω | ¬ Tendsto (fun j : ℤ ↦ |(j : ℝ) + U_seq k ω + q_seq k j ω|) cofinite atTop} =
      (fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω)) ⁻¹' Sᶜ from rfl,
      ← Measure.map_apply (hm_joint k) hS.compl, hjoint k, toMeasure_jointUnrootedLaw,
      Measure.map_apply (hm_unroot k) hS.compl]
    have hemp : ((fun z ↦ (unrootedPhase z, unrootedDisp (N_seq k) z,
        unrootedMeasure (N_seq k) z)) ⁻¹' Sᶜ) = ∅ := by
      ext z; simp only [mem_preimage, mem_compl_iff, S, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_not]
      rw [show (fun j : ℤ ↦ |(j : ℝ) + unrootedPhase z + unrootedDisp (N_seq k) z j|) =
        fun j : ℤ ↦ |unrootedPos (N_seq k) z j| from funext fun j ↦ by rw [unrootedPos_def]]
      exact tendsto_abs_unrootedPos_atTop (Nat.le_of_succ_le (hN2 k)) z
    rw [hemp, measure_empty]
  have hy_lim_abs : ∀ᵐ ω ∂P₀,
      Tendsto (fun j : ℤ ↦ |(j : ℝ) + U ω + q j ω|) cofinite atTop :=
    ae_tendsto_abs_atTop_of_sq_integrable hU ((eq_of_ae_tendsto_of_map_eq hU_seq hU (fun k ↦ by
      rw [show P₀.map (U_seq k) = (P₀.map fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω,
          ξ_seq k ω)).map Prod.fst from (Measure.map_map measurable_fst (hm_joint k)).symm,
        hjoint k, toMeasure_jointUnrootedLaw, Measure.map_map measurable_fst (hm_unroot k)]
      exact map_unrootedPhase_unrootingLaw ha0 β (Nat.le_of_succ_le (hN2 k))) hU_lim).trans
      uniformUnit_def) hq (fun j ↦
      map_eq_map_of_ae_tendsto (fun k ↦ hq_seq k j) (fun k ↦ hq_seq k 0)
        (hq j) (hq 0) (fun k ↦ by
          rw [hq_seq_law k j, hq_seq_law k 0]
          have hsh := congrArg (Measure.map (fun f : ℤ → ℝ ↦ f 0))
            (map_shift_unrootedDisp_unrootingLaw ha0 β (Nat.le_of_succ_le (hN2 k)) j)
          rw [Measure.map_map (measurable_pi_apply 0)
            (measurable_pi_iff.mpr fun i ↦ measurable_unrootedDisp_eval (N_seq k) (i + j)),
            Measure.map_map (measurable_pi_apply 0) (measurable_unrootedDisp (N_seq k))] at hsh
          simpa [Function.comp_def] using hsh)
        (hq_lim.mono fun _ h ↦ h j) (hq_lim.mono fun _ h ↦ h 0)) (hq_sq 0)
  have hcc_ae (f : C_c(ℝ, ℝ)) : ∀ᵐ ω ∂P₀,
      ∫ x, f x ∂(ξ ω : Measure ℝ) =
        ∫ x, f x ∂(matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω) : Measure ℝ) := by
    obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isBounded.subset_ball (0 : ℝ)
    obtain ⟨R, hR⟩ := exists_nat_ge (max R₀ 1)
    have hf_supp : ∀ x : ℝ, (R : ℝ) < |x| → f x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have hlt : |x| < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hm
        linarith [le_max_left R₀ 1]
    obtain ⟨C_f, hC_f⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f.continuous.continuousOn (s := Icc (-(R : ℝ)) (R : ℝ)))
    set M_f : ℝ := max C_f 1
    have hM_f_pos : 0 < M_f := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM_f_bd (x : ℝ) : |f x| ≤ M_f := by
      by_cases hx : x ∈ Icc (-(R : ℝ)) (R : ℝ)
      · exact (Real.norm_eq_abs (f x) ▸ hC_f x hx).trans (le_max_left _ _)
      · rw [mem_Icc, ← abs_le] at hx
        rw [hf_supp _ (not_le.mp hx), abs_zero]; exact hM_f_pos.le
    let Δ (k : ℕ) (ω : ℝ) : ℝ :=
      ∑' j : ℤ, |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)|
    have hΔ_meas (k : ℕ) : Measurable (Δ k) := Measurable.tsum fun j ↦
      continuous_abs.measurable.comp ((f.continuous.measurable.comp
        ((measurable_const.add (hU_seq k)).add (hq_seq k j))).sub
        (f.continuous.measurable.comp ((measurable_const.add hU).add (hq j))))
    have hΔ_tendsto : Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal (Δ k ω) ∂P₀) atTop (𝓝 0) := by
      refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
      by_cases hε_top : ε = ⊤
      · refine ⟨0, fun _ _ ↦ ?_⟩; simp [hε_top]
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      set C_tail : ℝ := 16 * (M_f + 1) * (K + 1)
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge (2 * C_tail / ε.toReal)
      set M : ℕ := max (2 * R + 2) (max M₀ 1)
      have hM_ge : 2 * R + 2 ≤ M := le_max_left _ _
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have htail_small : ENNReal.ofReal M_f *
          (2 * ENNReal.ofReal (8 * K * (M : ℝ) ^ (-1 : ℝ))) ≤ ε / 2 := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul hM_f_pos.le, ← ENNReal.ofReal_toReal hε_top,
          ← ENNReal.ofReal_div_of_pos zero_lt_two]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_neg hM_pos.le, Real.rpow_one]
        have h1 : M_f * (2 * (8 * K * (M : ℝ)⁻¹)) ≤ C_tail / (M : ℝ) := by
          dsimp [C_tail]; rw [div_eq_mul_inv]; nlinarith [hM_f_pos.le, inv_nonneg.mpr hM_pos.le]
        have h2 : C_tail / (M : ℝ) ≤ ε.toReal / 2 := by
          rw [div_le_div_iff₀ hM_pos zero_lt_two]
          have h3 : 2 * C_tail / ε.toReal ≤ (M : ℝ) :=
            hM₀.trans (Nat.cast_le.mpr ((le_max_left M₀ 1).trans (le_max_right _ _)))
          linarith [(div_le_iff₀ hε_pos).mp h3]
        linarith
      let sM : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
      have hfin_lim (j : ℤ) :
          Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal
            |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)| ∂P₀)
            atTop (𝓝 0) := by
        let g (k : ℕ) (ω : ℝ) : ℝ :=
          |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)|
        have hg_meas (k : ℕ) : Measurable (g k) :=
          continuous_abs.measurable.comp ((f.continuous.measurable.comp
            ((measurable_const.add (hU_seq k)).add (hq_seq k j))).sub
            (f.continuous.measurable.comp ((measurable_const.add hU).add (hq j))))
        have hg_bd (k : ℕ) (ω : ℝ) : ‖g k ω‖ ≤ 2 * M_f := by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          have hb1 := hM_f_bd ((j : ℝ) + U_seq k ω + q_seq k j ω)
          have hb2 := hM_f_bd ((j : ℝ) + U ω + q j ω)
          exact (abs_sub _ _).trans (by linarith)
        have hg_int (k : ℕ) : Integrable (g k) P₀ :=
          (integrable_const (2 * M_f)).mono' (hg_meas k).aestronglyMeasurable
            (Eventually.of_forall (hg_bd k))
        have hint_lim : Tendsto (fun k ↦ ∫ ω, g k ω ∂P₀) atTop (𝓝 0) :=
          (tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M_f)
            (fun k ↦ (hg_meas k).aestronglyMeasurable) (integrable_const _)
            (fun k ↦ Eventually.of_forall (hg_bd k))
            ((hU_lim.and hq_lim).mono fun ω ⟨hUω, hqω⟩ ↦ by
              have hcont_f : Continuous fun p : ℝ × ℝ ↦
                  |f ((j : ℝ) + p.1 + p.2) - f ((j : ℝ) + U ω + q j ω)| :=
                continuous_abs.comp ((f.continuous.comp ((continuous_const.add continuous_fst).add
                  continuous_snd)).sub continuous_const)
              simpa [Function.comp_def] using
                (hcont_f.tendsto (U ω, q j ω)).comp (hUω.prodMk_nhds (hqω j)))).trans_eq
            (by simp)
        have hlin_eq (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (g k ω) ∂P₀ = ENNReal.ofReal (∫ ω, g k ω ∂P₀) :=
          (ofReal_integral_eq_lintegral_ofReal (hg_int k)
            (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
        change Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal (g k ω) ∂P₀) atTop (𝓝 0)
        simp_rw [hlin_eq]
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_lim).trans_eq (by simp)
      have hex_k (j : ℤ) : ∃ k₁, ∀ k ≥ k₁, ∫⁻ ω, ENNReal.ofReal
          |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)| ∂P₀ ≤
          (ε / 2) / sM.card :=
        ENNReal.tendsto_atTop_zero.mp (hfin_lim j) _
          (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (ENNReal.natCast_ne_top sM.card))
      choose k_fn hk_fn using hex_k
      let k₀ : ℕ := sM.sup k_fn
      have hk₀ (k : ℕ) (hk : k₀ ≤ k) : (∑ j ∈ sM, ∫⁻ ω, ENNReal.ofReal
          |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)| ∂P₀) ≤ ε / 2 := by
        calc ∑ j ∈ sM, ∫⁻ ω, ENNReal.ofReal
              |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)| ∂P₀
            ≤ ∑ _ ∈ sM, ((ε / 2) / sM.card) :=
              Finset.sum_le_sum fun j hj ↦ hk_fn j k ((Finset.le_sup hj).trans hk)
          _ = (sM.card : ℝ≥0∞) * ((ε / 2) / sM.card) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ε / 2 := ENNReal.mul_div_le
      refine ⟨k₀, fun k hk ↦ ?_⟩
      have hterm_le (j : ℤ) (ω : ℝ) : ENNReal.ofReal
          |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)| ≤
          (if j ∈ sM then ENNReal.ofReal
            |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)| else 0) +
          ENNReal.ofReal M_f * (if (M : ℤ) < |j| then
            (Icc (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + U_seq k ω + q_seq k j ω) +
            (Icc (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + U ω + q j ω) else 0) := by
        by_cases hj : j ∈ sM
        · have hnot : ¬ (M : ℤ) < |j| := by
            dsimp only [sM] at hj; rw [Finset.mem_Icc, ← abs_le] at hj; exact not_lt.mpr hj
          simp [hj, hnot]
        · have hlt : (M : ℤ) < |j| := by
            dsimp only [sM] at hj; rw [Finset.mem_Icc, ← abs_le] at hj; exact not_le.mp hj
          simp only [hj, hlt, ↓reduceIte, zero_add]
          have hbd1 {x : ℝ} (hx : x ∉ Icc (-(R : ℝ)) (R : ℝ)) : f x = 0 := by
            rw [mem_Icc, ← abs_le] at hx; exact hf_supp _ (not_le.mp hx)
          by_cases h1 : (j : ℝ) + U_seq k ω + q_seq k j ω ∈ Icc (-(R : ℝ)) (R : ℝ) <;>
          by_cases h2 : (j : ℝ) + U ω + q j ω ∈ Icc (-(R : ℝ)) (R : ℝ)
          · simp only [h1, h2, indicator_of_mem, Pi.one_apply, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one zero_le_one, ← ENNReal.ofReal_mul hM_f_pos.le]
            refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
            linarith [hM_f_bd ((j : ℝ) + U_seq k ω + q_seq k j ω),
              hM_f_bd ((j : ℝ) + U ω + q j ω)]
          · simp only [h1, indicator_of_mem, Pi.one_apply, hbd1 h2, sub_zero]
            have hnot2 : (Icc (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ≥0∞)
                ((j : ℝ) + U ω + q j ω) = 0 := indicator_of_notMem h2 _
            rw [hnot2, add_zero, mul_one]; exact ENNReal.ofReal_le_ofReal (hM_f_bd _)
          · simp only [h2, indicator_of_mem, Pi.one_apply, hbd1 h1, zero_sub, abs_neg]
            have hnot1 : (Icc (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ≥0∞)
                ((j : ℝ) + U_seq k ω + q_seq k j ω) = 0 := indicator_of_notMem h1 _
            rw [hnot1, zero_add, mul_one]; exact ENNReal.ofReal_le_ofReal (hM_f_bd _)
          · simp [h1, h2, hbd1 h1, hbd1 h2]
      have hlin_split : ∫⁻ ω, ENNReal.ofReal (Δ k ω) ∂P₀ ≤
          (∑ j ∈ sM, ∫⁻ ω, ENNReal.ofReal
            |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)| ∂P₀) +
          ENNReal.ofReal M_f * (2 * ENNReal.ofReal (8 * K * (M : ℝ) ^ (-1 : ℝ))) := by
        let term (j : ℤ) (ω : ℝ) : ℝ≥0∞ :=
          ENNReal.ofReal |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)|
        let tailSeq (ω : ℝ) : ℝ≥0∞ := ∑' j : ℤ, if (M : ℤ) < |j| then
          (Icc (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + U_seq k ω + q_seq k j ω)
          else 0
        let tailLim (ω : ℝ) : ℝ≥0∞ := ∑' j : ℤ, if (M : ℤ) < |j| then
          (Icc (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + U ω + q j ω) else 0
        have hpt (ω : ℝ) : ENNReal.ofReal (Δ k ω) ≤
            (∑ j ∈ sM, term j ω) + ENNReal.ofReal M_f * (tailSeq ω + tailLim ω) := by
          have hofReal_le : ENNReal.ofReal (Δ k ω) ≤ ∑' j : ℤ, term j ω := by
            by_cases hs : Summable fun j : ℤ ↦
                |f ((j : ℝ) + U_seq k ω + q_seq k j ω) - f ((j : ℝ) + U ω + q j ω)|
            · exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs).le
            · simp only [Δ, tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]; exact bot_le
          refine hofReal_le.trans ((tsum_le_tsum fun j ↦ hterm_le j ω).trans_eq ?_)
          rw [tsum_add, tsum_eq_sum (s := sM) fun _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj,
            Finset.sum_congr rfl fun _ hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h,
            ENNReal.tsum_mul_left]
          congr 1; simp_rw [ite_add_zero]; rw [tsum_add]
        have hm_term (j : ℤ) : Measurable (term j) := ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp ((f.continuous.measurable.comp
            ((measurable_const.add (hU_seq k)).add (hq_seq k j))).sub
            (f.continuous.measurable.comp ((measurable_const.add hU).add (hq j)))))
        have hm_ind (g : ℤ → ℝ → ℝ) (hg : ∀ j, Measurable (g j)) :
            Measurable fun ω ↦ ∑' j : ℤ, if (M : ℤ) < |j| then
              (Icc (-(R : ℝ)) (R : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (g j ω) else 0 :=
          Measurable.tsum fun j ↦ by
            by_cases hj : (M : ℤ) < |j|
            · simp only [hj,
              ↓reduceIte]; exact (measurable_one.indicator measurableSet_Icc).comp (hg j)
            · simp [hj]
        have hm_tS : Measurable tailSeq :=
          hm_ind (fun j ω ↦ (j : ℝ) + U_seq k ω + q_seq k j ω) fun j ↦
            (measurable_const.add (hU_seq k)).add (hq_seq k j)
        have hm_tL : Measurable tailLim :=
          hm_ind (fun j ω ↦ (j : ℝ) + U ω + q j ω) fun j ↦
            (measurable_const.add hU).add (hq j)
        have hsum_lint (t : Finset ℤ) :
            ∫⁻ ω, ∑ j ∈ t, term j ω ∂P₀ = ∑ j ∈ t, ∫⁻ ω, term j ω ∂P₀ :=
          Finset.induction (by simp) (fun j _ hj ih ↦ by
            simp only [Finset.sum_insert hj]; rw [lintegral_add_left (hm_term j), ih]) t
        refine (lintegral_mono hpt).trans ?_
        rw [lintegral_add_left (Finset.measurable_sum _ fun j _ ↦ hm_term j), hsum_lint sM,
          lintegral_const_mul' (ENNReal.ofReal M_f) (fun a ↦ tailSeq a + tailLim a)
            ENNReal.ofReal_ne_top, lintegral_add_left hm_tS]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ bot_le)
        have hb1 := remote_label_lintegral_tail_le hK (hU_seq k) (hU_seq_mem k) (hq_seq k)
          (fun j ↦ (hq_seq_sq k j).1) (fun j ↦ (hq_seq_sq k j).2) R M hM_ge
        have hb2 := remote_label_lintegral_tail_le hK hU hU_mem hq hq_sq hq_bd R M hM_ge
        exact (add_le_add hb1 hb2).trans_eq (two_mul _).symm
      exact hlin_split.trans ((add_le_add (hk₀ k hk) htail_small).trans_eq (ENNReal.add_halves ε))
    have hex_sub (m M : ℕ) : ∃ k ≥ M, ∫⁻ ω, ENNReal.ofReal (Δ k ω) ∂P₀ ≤ (1 / 2 : ℝ≥0∞) ^ m := by
      obtain ⟨k₁, hk₁⟩ := ENNReal.tendsto_atTop_zero.mp hΔ_tendsto _
        (ENNReal.pow_pos (ENNReal.div_pos one_ne_zero (by simp : (2 : ℝ≥0∞) ≠ ⊤)) m)
      exact ⟨max k₁ M, le_max_right _ _, hk₁ _ (le_max_left _ _)⟩
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex_sub 0 0)) fun m prev ↦
      Classical.choose (hex_sub (m + 1) (prev + 1))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      (Classical.choose_spec (hex_sub (m + 1) (ψ m + 1))).1
    have hψ_bd (m : ℕ) : ∫⁻ ω, ENNReal.ofReal (Δ (ψ m) ω) ∂P₀ ≤ (1 / 2 : ℝ≥0∞) ^ m := by
      cases m with
      | zero => exact (Classical.choose_spec (hex_sub 0 0)).2
      | succ m => exact (Classical.choose_spec (hex_sub (m + 1) (ψ m + 1))).2
    have hae_Δ_zero : ∀ᵐ ω ∂P₀, Tendsto (fun m ↦ Δ (ψ m) ω) atTop (𝓝 0) := by
      have hsum_lt : ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal (Δ (ψ m) ω)) ∂P₀ < ∞ := by
        rw [lintegral_tsum (f := fun m ω ↦ ENNReal.ofReal (Δ (ψ m) ω))
          fun m ↦ (ENNReal.measurable_ofReal.comp (hΔ_meas (ψ m))).aemeasurable]
        calc ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal (Δ (ψ m) ω) ∂P₀
            ≤ ∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m := tsum_le_tsum hψ_bd
          _ < ∞ := by rw [ENNReal.tsum_geometric]; norm_num
      refine (ae_lt_top (Measurable.tsum fun m ↦ ENNReal.measurable_ofReal.comp
        (hΔ_meas (ψ m))) hsum_lt.ne).mono fun ω hω ↦ ?_
      refine ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)).congr' (Eventually.of_forall fun _ ↦ ?_)
      exact ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ abs_nonneg _)
    filter_upwards [hξ_lim, ae_all_iff.mpr hξ_seq_eq, ae_all_iff.mpr hy_seq_abs,
      hy_lim_abs, hae_Δ_zero] with ω hξω hξseqω hyseqω hylimω hΔω
    have hlim₁ : Tendsto (fun m ↦ ∫ x, f x ∂(ξ_seq (ψ m) ω : Measure ℝ)) atTop
        (𝓝 (∫ x, f x ∂(ξ ω : Measure ℝ))) :=
      (CountingMeasure.tendsto_iff_forall_integral_tendsto.mp (hξω.comp hψ_mono.tendsto_atTop)) f
    have hlim₂ : Tendsto (fun m ↦ ∫ x, f x ∂(ξ_seq (ψ m) ω : Measure ℝ)) atTop
        (𝓝 (∫ x, f x ∂(matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω) : Measure ℝ))) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hΔω (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
      rw [hξseqω (ψ m), integral_matchingMeasure_cc (hyseqω (ψ m)) f,
        integral_matchingMeasure_cc hylimω f,
        ← (summable_cc_comp_of_tendsto_abs (hyseqω (ψ m)) f).tsum_sub
          (summable_cc_comp_of_tendsto_abs hylimω f)]
      exact norm_tsum_le_tsum_norm ((summable_cc_comp_of_tendsto_abs (hyseqω (ψ m)) f).sub
        (summable_cc_comp_of_tendsto_abs hylimω f)).norm
    exact tendsto_nhds_unique hlim₁ hlim₂
  exact (ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q₀ ↦ ae_all_iff.mpr fun n ↦
    hcc_ae (ratTentCc p q₀ n)).mono fun _ hω ↦ countingMeasure_eq_of_forall_integral_ratTentCc hω

/-! ### 4. Unit Intensity and Joint Spatial Stationarity of the Matching -/

private lemma tsum_setLIntegral_Ico_zero_one_real (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∑' j : ℤ, ∫⁻ u in Ico (0 : ℝ) 1, g ((j : ℝ) + u)) = ∫⁻ t, g t := by
  have hpiece (j : ℤ) :
      (∫⁻ u in Ico (0 : ℝ) 1, g ((j : ℝ) + u)) = ∫⁻ t in Ico (j : ℝ) ((j : ℝ) + 1), g t := by
    have hmp := measurePreserving_add_left volume (j : ℝ)
    have himg : ((j : ℝ) + ·) ⁻¹' Ico (j : ℝ) ((j : ℝ) + 1) = Ico (0 : ℝ) 1 := by ext u; simp
    symm; nth_rw 1 [← hmp.map_eq]
    rw [setLIntegral_map measurableSet_Ico hg hmp.measurable, himg]
  have hdisj : Pairwise fun i j : ℤ ↦
      Disjoint (Ico (i : ℝ) ((i : ℝ) + 1)) (Ico (j : ℝ) ((j : ℝ) + 1)) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
        linarith [hxi.2, hxj.1]
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
        linarith [hxj.2, hxi.1])
  have hcover : (⋃ j : ℤ, Ico (j : ℝ) ((j : ℝ) + 1)) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  simp_rw [hpiece]
  rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj, hcover, setLIntegral_univ]

private lemma bind_toMeasure_eq_volume_of_matching {U : ℝ → ℝ} {q : ℤ → ℝ → ℝ}
    {ξ : ℝ → CountingMeasure ℝ} (hU : Measurable U)
    (hU_law : (volume.restrict (Ico (0 : ℝ) 1)).map U = uniformUnit)
    (hq : ∀ j, Measurable (q j))
    (hq_law : ∀ j, (volume.restrict (Ico (0 : ℝ) 1)).map (q j) =
      (volume.restrict (Ico (0 : ℝ) 1)).map (q 0))
    (hq_indep : ∀ j, IndepFun U (q j) (volume.restrict (Ico (0 : ℝ) 1)))
    (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) (volume.restrict (Ico (0 : ℝ) 1)))
    (hξ : Measurable ξ)
    (hξ_rep : ξ =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      fun ω ↦ matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) :
    ((volume.restrict (Ico (0 : ℝ) 1)).map ξ).bind CountingMeasure.toMeasure = volume := by
  let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P₀ :=
    ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one
  have _ := isProbabilityMeasure_uniformUnit
  have _ : IsProbabilityMeasure (P₀.map (q 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hq 0).aemeasurable).mpr inferInstance
  have hy_abs := ae_tendsto_abs_atTop_of_sq_integrable hU (hU_law.trans uniformUnit_def)
    hq hq_law hq_sq
  symm; refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  rw [Measure.bind_apply measurableSet_Ioc CountingMeasure.measurable_toMeasure.aemeasurable]
  have hm_eval : Measurable fun η : CountingMeasure ℝ ↦ (η : Measure ℝ) (Ioc a b) :=
    (Measure.measurable_coe measurableSet_Ioc).comp CountingMeasure.measurable_toMeasure
  rw [lintegral_map hm_eval hξ]
  have hae_eval : (fun ω ↦ (ξ ω : Measure ℝ) (Ioc a b)) =ᵐ[P₀]
      fun ω ↦ ∑' j : ℤ, (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + U ω + q j ω) := by
    filter_upwards [hξ_rep, hy_abs] with ω hξω hyω
    rw [hξω, matchingMeasure_toMeasure hyω, Measure.sum_apply _ measurableSet_Ioc]
    exact tsum_congr fun j ↦ Measure.dirac_apply' _ measurableSet_Ioc
  rw [lintegral_congr_ae hae_eval, lintegral_tsum (f := fun (j : ℤ) (ω : ℝ) ↦
      (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + U ω + q j ω)) fun j ↦
      ((measurable_one.indicator measurableSet_Ioc).comp
        ((measurable_const.add hU).add (hq j))).aemeasurable]
  have hterm (j : ℤ) :
      ∫⁻ ω, (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + U ω + q j ω) ∂P₀ =
      ∫⁻ x, (∫⁻ u in Ico (0 : ℝ) 1, (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + u + x))
        ∂(P₀.map (q 0)) := by
    have hm : Measurable fun p : ℝ × ℝ ↦ (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + p.1 + p.2) :=
      (measurable_one.indicator measurableSet_Ioc).comp
        ((measurable_const.add measurable_fst).add measurable_snd)
    rw [← lintegral_map hm (hU.prodMk (hq j)),
      (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable (hq j).aemeasurable).mp (hq_indep j),
      hU_law, hq_law j, lintegral_prod_symm _ hm.aemeasurable, uniformUnit_def]
  simp_rw [hterm]
  let φ (j : ℤ) : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + p.1 + p.2)
  have hφ (j : ℤ) : Measurable (φ j) := (measurable_one.indicator measurableSet_Ioc).comp
    ((measurable_const.add measurable_fst).add measurable_snd)
  have hm_slice (j : ℤ) : Measurable fun x : ℝ ↦
      ∫⁻ u in Ico (0 : ℝ) 1, (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + u + x) := by
    simpa only [φ] using (hφ j).lintegral_prod_left' (μ := volume.restrict (Ico (0 : ℝ) 1))
  rw [← lintegral_tsum (f := fun (j : ℤ) (x : ℝ) ↦
      ∫⁻ u in Ico (0 : ℝ) 1, (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + u + x))
    fun j ↦ (hm_slice j).aemeasurable]
  have hslice (x : ℝ) :
      (∑' j : ℤ, ∫⁻ u in Ico (0 : ℝ) 1, (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) ((j : ℝ) + u + x)) =
      volume (Ioc a b) := by
    have hpre_m : MeasurableSet ((· + x) ⁻¹' Ioc a b) :=
      measurableSet_Ioc.preimage (measurable_id.add_const x)
    let gx : ℝ → ℝ≥0∞ := ((· + x) ⁻¹' Ioc a b).indicator 1
    have hgx_eq (t : ℝ) : (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) (t + x) = gx t := by
      dsimp [gx]
      by_cases h : t + x ∈ Ioc a b
      · rw [indicator_of_mem h, indicator_of_mem (show t ∈ (· + x) ⁻¹' Ioc a b from h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (show t ∉ (· + x) ⁻¹' Ioc a b from h)]
    simp_rw [hgx_eq]
    rw [tsum_setLIntegral_Ico_zero_one_real gx (measurable_one.indicator hpre_m),
      lintegral_indicator_one hpre_m,
      (measurePreserving_add_right volume x).measure_preimage measurableSet_Ioc.nullMeasurableSet]
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]

private lemma measurePreserving_fract_sub_uniformUnit (t : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ Int.fract (u - t)) uniformUnit uniformUnit where
  measurable := (measurable_fract (R := ℝ)).comp (measurable_id.sub measurable_const)
  map_eq := by
    have hm_f : Measurable (fun u : ℝ ↦ Int.fract (u - t)) :=
      (measurable_fract (R := ℝ)).comp (measurable_id.sub measurable_const)
    ext B hB
    rw [Measure.map_apply hm_f hB, uniformUnit_def, Measure.restrict_apply (hm_f hB)]
    let P (m : ℤ) : Set ℝ := {u ∈ Ico (0 : ℝ) 1 | ⌊u - t⌋ = m}
    have hPm (m : ℤ) : MeasurableSet (P m) := measurableSet_Ico.inter
      (measurableSet_eq_fun (Int.measurable_floor.comp (measurable_id.sub measurable_const))
        measurable_const)
    have hdisj : Pairwise fun m₁ m₂ : ℤ ↦ Disjoint ((fun u ↦ Int.fract (u - t)) ⁻¹' B ∩ P m₁)
        ((fun u ↦ Int.fract (u - t)) ⁻¹' B ∩ P m₂) := fun m₁ m₂ hne ↦
      Set.disjoint_left.mpr fun _ hu₁ hu₂ ↦ hne (hu₁.2.2.symm.trans hu₂.2.2)
    have hunion : (fun u ↦ Int.fract (u - t)) ⁻¹' B ∩ Ico (0 : ℝ) 1 =
        ⋃ m : ℤ, ((fun u ↦ Int.fract (u - t)) ⁻¹' B ∩ P m) := by
      ext u; simp only [mem_inter_iff, mem_preimage, P, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨hb, hu⟩ ↦ ⟨⌊u - t⌋, hb, hu, rfl⟩, fun ⟨_, hb, hu, _⟩ ↦ ⟨hb, hu⟩⟩
    have hpiece (m : ℤ) : volume ((fun u ↦ Int.fract (u - t)) ⁻¹' B ∩ P m) =
        volume (Ico (-(t + (m : ℝ))) (1 - (t + (m : ℝ))) ∩ (B ∩ Ico (0 : ℝ) 1)) := by
      have hpre : (fun u ↦ Int.fract (u - t)) ⁻¹' B ∩ P m = (· + (-(t + (m : ℝ)))) ⁻¹'
          (Ico (-(t + (m : ℝ))) (1 - (t + (m : ℝ))) ∩ (B ∩ Ico (0 : ℝ) 1)) := by
        ext u; simp only [mem_inter_iff, mem_preimage, P, mem_ofPred_eq, mem_Ico, Int.fract]
        refine ⟨fun ⟨hb, ⟨hu0, hu1⟩, hfl⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, hb, hx0, hx1⟩ ↦ ?_⟩
        · subst hfl; refine ⟨⟨by linarith, by linarith⟩, by convert hb using 2; ring,
            by linarith [Int.floor_le (u - t)], by linarith [Int.lt_floor_add_one (u - t)]⟩
        · have hfl : ⌊u - t⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
          exact ⟨by convert hb using 2; rw [hfl]; ring, ⟨by linarith, by linarith⟩, hfl⟩
      rw [hpre]; exact (measurePreserving_add_right volume (-(t + (m : ℝ)))).measure_preimage
        (measurableSet_Ico.inter (hB.inter measurableSet_Ico)).nullMeasurableSet
    rw [hunion, measure_iUnion hdisj fun m ↦ (hm_f hB).inter (hPm m)]
    simp_rw [hpiece]
    have hdisj2 : Pairwise fun m₁ m₂ : ℤ ↦
        Disjoint (Ico (-(t + (m₁ : ℝ))) (1 - (t + (m₁ : ℝ))) ∩ (B ∩ Ico (0 : ℝ) 1))
          (Ico (-(t + (m₂ : ℝ))) (1 - (t + (m₂ : ℝ))) ∩ (B ∩ Ico (0 : ℝ) 1)) := fun m₁ m₂ hne ↦
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (by omega : m₁ + 1 ≤ m₂)
          linarith [hx₁.1.1, hx₂.1.2]
        · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (by omega : m₂ + 1 ≤ m₁)
          linarith [hx₁.1.2, hx₂.1.1])
    have hunion2 : (⋃ m : ℤ, Ico (-(t + (m : ℝ))) (1 - (t + (m : ℝ))) ∩ (B ∩ Ico (0 : ℝ) 1)) =
        B ∩ Ico (0 : ℝ) 1 := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_Ico]
      exact ⟨fun ⟨_, _, hb, hx⟩ ↦ ⟨hb, hx⟩, fun ⟨hb, hx⟩ ↦ ⟨-⌊x + t⌋,
        ⟨by push_cast; linarith [Int.floor_le (x + t)],
         by push_cast; linarith [Int.lt_floor_add_one (x + t)]⟩, hb, hx⟩⟩
    rw [← measure_iUnion hdisj2 fun _ ↦
      measurableSet_Ico.inter (hB.inter measurableSet_Ico), hunion2, Measure.restrict_apply hB]

private lemma iterate_pathShift_eq : ∀ (k : ℕ) (f : ℤ → ℝ) (j : ℤ),
    (pathShift^[k] f) j = f (j + k) ∧ (pathShift.symm^[k] f) j = f (j - k)
  | 0, _, _ => by simp
  | k + 1, f, j => by
    simp only [Function.iterate_succ_apply', pathShift_apply, pathShift_symm_apply]
    exact ⟨(iterate_pathShift_eq k f _).1.trans (by congr 1; omega),
      (iterate_pathShift_eq k f _).2.trans (by congr 1; omega)⟩

private lemma measurePreserving_sub_int_of_shift_invariant {μ : Measure (ℤ → ℝ)}
    (hshift : MeasurePreserving pathShift μ μ) (m : ℤ) :
    MeasurePreserving (fun f : ℤ → ℝ ↦ fun j : ℤ ↦ f (j - m)) μ μ := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · have heq : (fun f : ℤ → ℝ ↦ fun j : ℤ ↦ f (j - (k : ℤ))) = pathShift.symm^[k] :=
      funext fun f ↦ funext fun j ↦ (iterate_pathShift_eq k f j).2.symm
    rw [heq]; exact hshift.symm.iterate k
  · have heq : (fun f : ℤ → ℝ ↦ fun j : ℤ ↦ f (j - -(k : ℤ))) = pathShift^[k] :=
      funext fun f ↦ funext fun j ↦ by
        rw [sub_neg_eq_add]; exact (iterate_pathShift_eq k f j).1.symm
    rw [heq]; exact hshift.iterate k

private lemma isStationaryMarkedRandomMeasure_matching {U : ℝ → ℝ} {q : ℤ → ℝ → ℝ}
    (hU : Measurable U) (hU_law : (volume.restrict (Ico (0 : ℝ) 1)).map U = uniformUnit)
    (hq : ∀ j, Measurable (q j))
    (hq_shift : (volume.restrict (Ico (0 : ℝ) 1)).map (fun ω j ↦ q (j + 1) ω) =
      (volume.restrict (Ico (0 : ℝ) 1)).map (fun ω j ↦ q j ω))
    (hq_indep : IndepFun U (fun ω j ↦ q j ω) (volume.restrict (Ico (0 : ℝ) 1))) :
    ProbabilityTheory.IsStationaryMarkedRandomMeasure (volume.restrict (Ico (0 : ℝ) 1))
      (fun ω ↦ Measure.sum fun j : ℤ ↦ Measure.dirac ((j : ℝ) + U ω, q j ω)) := by
  let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P₀ :=
    ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one
  have _ := isProbabilityMeasure_uniformUnit
  let Q : ℝ → (ℤ → ℝ) := fun ω j ↦ q j ω
  have hQ : Measurable Q := Measurable.of_eval hq
  have _ : IsProbabilityMeasure (P₀.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance
  let Ψ : ℝ × (ℤ → ℝ) → Measure (ℝ × ℝ) :=
    fun p ↦ Measure.sum fun j : ℤ ↦ Measure.dirac ((j : ℝ) + p.1, p.2 j)
  have hΨ_meas : Measurable Ψ := TauCeti.MeasureTheory.measurable_sum_dirac.comp
    (measurable_pi_iff.mpr fun j ↦
      (measurable_const.add measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hM_meas : Measurable (fun ω ↦ Ψ (U ω, Q ω)) := hΨ_meas.comp (hU.prodMk hQ)
  have hshift_eq : pathShift ∘ Q = fun ω j ↦ q (j + 1) ω := by
    ext ω j; simp [pathShift_apply, Q]
  have hshift_mp : MeasurePreserving pathShift (P₀.map Q) (P₀.map Q) :=
    ⟨pathShift.measurable, (Measure.map_map pathShift.measurable hQ).trans
      (hshift_eq ▸ hq_shift)⟩
  rw [ProbabilityTheory.isStationaryMarkedRandomMeasure_iff]
  refine ⟨inferInstance, hM_meas, fun t ↦ ?_⟩
  let T : ℝ × (ℤ → ℝ) → ℝ × (ℤ → ℝ) :=
    fun p ↦ (Int.fract (p.1 - t), fun j : ℤ ↦ p.2 (j - ⌊p.1 - t⌋))
  have hT_meas : Measurable T := by
    refine ((measurable_fract (R := ℝ)).comp (measurable_fst.sub measurable_const)).prodMk
      (measurable_pi_iff.mpr fun j ↦ ?_)
    have hm1 : Measurable fun r : (ℤ → ℝ) × ℤ ↦ r.1 (j - r.2) :=
      measurable_from_prod_countable_left fun m : ℤ ↦ measurable_pi_apply (j - m)
    have hm2 : Measurable fun p : ℝ × (ℤ → ℝ) ↦ (p.2, ⌊p.1 - t⌋) :=
      measurable_snd.prodMk (Int.measurable_floor.comp (measurable_fst.sub measurable_const))
    exact hm1.comp hm2
  have hΨ_shift (p : ℝ × (ℤ → ℝ)) : (Ψ p).markedShift t = Ψ (T p) := by
    ext A hA
    have hm1 : Measurable fun q : ℝ × ℝ ↦ (q.1 - t, q.2) :=
      (measurable_fst.sub measurable_const).prodMk measurable_snd
    dsimp only [Ψ]
    rw [Measure.markedShift_apply, Measure.sum_apply _ (hm1 hA), Measure.sum_apply _ hA]
    simp_rw [Measure.dirac_apply' _ (hm1 hA), Measure.dirac_apply' _ hA]
    let m : ℤ := ⌊p.1 - t⌋
    rw [← (Equiv.subRight m).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have hpt_eq : ((j - m : ℤ) : ℝ) + p.1 - t = (j : ℝ) + Int.fract (p.1 - t) := by
      simp only [Int.cast_sub, m]; linarith [Int.floor_add_fract (p.1 - t)]
    have hmem : ((((j - m : ℤ) : ℝ) + p.1, p.2 (j - m)) ∈
        (fun q : ℝ × ℝ ↦ (q.1 - t, q.2)) ⁻¹' A) ↔
        ((j : ℝ) + Int.fract (p.1 - t), p.2 (j - m)) ∈ A := by
      simp only [mem_preimage, hpt_eq]
    simp only [Equiv.subRight_apply, T, m]
    by_cases h1 : (((j - m : ℤ) : ℝ) + p.1, p.2 (j - m)) ∈
        (fun q : ℝ × ℝ ↦ (q.1 - t, q.2)) ⁻¹' A
    · rw [indicator_of_mem h1, indicator_of_mem (hmem.mp h1)]; rfl
    · rw [indicator_of_notMem h1, indicator_of_notMem (mt hmem.mpr h1)]
  have hT_mp : MeasurePreserving T (uniformUnit.prod (P₀.map Q)) (uniformUnit.prod (P₀.map Q)) := by
    refine ⟨hT_meas, ?_⟩
    ext E hE
    rw [Measure.map_apply hT_meas hE, Measure.prod_apply (hT_meas hE), Measure.prod_apply hE]
    have hslice (u : ℝ) :
        (P₀.map Q) (Prod.mk u ⁻¹' (T ⁻¹' E)) =
        (P₀.map Q) (Prod.mk (Int.fract (u - t)) ⁻¹' E) := by
      let S_m : (ℤ → ℝ) → (ℤ → ℝ) := fun f j ↦ f (j - ⌊u - t⌋)
      have hpre : Prod.mk u ⁻¹' (T ⁻¹' E) = S_m ⁻¹' (Prod.mk (Int.fract (u - t)) ⁻¹' E) := rfl
      rw [hpre]
      exact (measurePreserving_sub_int_of_shift_invariant hshift_mp ⌊u - t⌋).measure_preimage
        (measurable_prodMk_left hE).nullMeasurableSet
    simp_rw [hslice]
    have hmeas_g : Measurable fun v : ℝ ↦ (P₀.map Q) (Prod.mk v ⁻¹' E) := by
      have heq : (fun v : ℝ ↦ (P₀.map Q) (Prod.mk v ⁻¹' E)) =
          fun v : ℝ ↦ ∫⁻ y, E.indicator (1 : ℝ × (ℤ → ℝ) → ℝ≥0∞) (v, y) ∂(P₀.map Q) := by
        ext v; rw [← lintegral_indicator_one (measurable_prodMk_left hE)]
        exact lintegral_congr fun y ↦ by by_cases hy : (v, y) ∈ E <;> simp [hy]
      rw [heq]; exact (measurable_one.indicator hE).lintegral_prod_right'
    rw [← lintegral_map hmeas_g (measurePreserving_fract_sub_uniformUnit t).measurable,
      (measurePreserving_fract_sub_uniformUnit t).map_eq]
  have hjoint_law : P₀.map (fun ω ↦ (U ω, Q ω)) = uniformUnit.prod (P₀.map Q) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hQ.aemeasurable).mp hq_indep,
      hU_law]
  refine ⟨((Measure.measurable_markedShift t).comp hM_meas).aemeasurable, hM_meas.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (Ψ (U ω, Q ω)).markedShift t) = (Ψ ∘ T) ∘ fun ω ↦ (U ω, Q ω) :=
    funext fun ω ↦ hΨ_shift (U ω, Q ω)
  rw [hcomp, ← Measure.map_map (hΨ_meas.comp hT_meas) (hU.prodMk hQ), hjoint_law,
    ← Measure.map_map hΨ_meas hT_meas, hT_mp.map_eq, ← hjoint_law,
    Measure.map_map hΨ_meas (hU.prodMk hQ)]
  rfl

private lemma isStationaryRandomMeasure_of_matching {U : ℝ → ℝ} {q : ℤ → ℝ → ℝ}
    {ξ : ℝ → CountingMeasure ℝ} (hU : Measurable U)
    (hU_law : (volume.restrict (Ico (0 : ℝ) 1)).map U = uniformUnit)
    (hq : ∀ j, Measurable (q j))
    (hq_shift : (volume.restrict (Ico (0 : ℝ) 1)).map (fun ω j ↦ q (j + 1) ω) =
      (volume.restrict (Ico (0 : ℝ) 1)).map (fun ω j ↦ q j ω))
    (hq_indep : IndepFun U (fun ω j ↦ q j ω) (volume.restrict (Ico (0 : ℝ) 1)))
    (hq_sq : Integrable (fun ω ↦ (q 0 ω) ^ 2) (volume.restrict (Ico (0 : ℝ) 1)))
    (hξ : Measurable ξ)
    (hξ_rep : ξ =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      fun ω ↦ matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) :
    ProbabilityTheory.IsStationaryRandomMeasure (volume.restrict (Ico (0 : ℝ) 1))
      (fun ω ↦ (ξ ω : Measure ℝ)) := by
  let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P₀ :=
    ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one
  have hmarked := isStationaryMarkedRandomMeasure_matching hU hU_law hq hq_shift hq_indep
  let Φ : Measure (ℝ × ℝ) → Measure ℝ := fun M ↦ M.map (fun p : ℝ × ℝ ↦ p.1 + p.2)
  have hΦ : Measurable Φ := Measure.measurable_map _ (measurable_fst.add measurable_snd)
  have hξ_toM : Measurable fun ω ↦ (ξ ω : Measure ℝ) := CountingMeasure.measurable_toMeasure.comp hξ
  have hy_abs := ae_tendsto_abs_atTop_of_sq_integrable hU (hU_law.trans uniformUnit_def) hq
    (marginal_eq_of_shift_invariant hq hq_shift) hq_sq
  have hae_eq : (fun ω ↦ Φ (Measure.sum fun j : ℤ ↦ Measure.dirac ((j : ℝ) + U ω, q j ω))) =ᵐ[P₀]
      fun ω ↦ (ξ ω : Measure ℝ) := by
    filter_upwards [hξ_rep, hy_abs] with ω hξω hyω
    dsimp only [Φ]
    rw [hξω, matchingMeasure_toMeasure hyω,
      Measure.map_sum (f :=
        fun p : ℝ × ℝ ↦ p.1 + p.2) (measurable_fst.add measurable_snd).aemeasurable]
    congr 1; funext j
    exact Measure.map_dirac' (f := fun p : ℝ × ℝ ↦ p.1 + p.2) (measurable_fst.add measurable_snd) _
  rw [ProbabilityTheory.isStationaryRandomMeasure_iff]
  refine ⟨inferInstance, hξ_toM, fun t ↦ ?_⟩
  have hId0 := (hmarked.identDistrib_markedShift t).comp hΦ
  change IdentDistrib (fun ω ↦ Φ ((Measure.sum fun j : ℤ ↦
      Measure.dirac ((j : ℝ) + U ω, q j ω)).markedShift t))
    (fun ω ↦ Φ (Measure.sum fun j : ℤ ↦ Measure.dirac ((j : ℝ) + U ω, q j ω))) P₀ P₀ at hId0
  have hshift_comm : (fun ω ↦ Φ ((Measure.sum fun j : ℤ ↦
      Measure.dirac ((j : ℝ) + U ω, q j ω)).markedShift t)) =
      fun ω ↦ (Φ (Measure.sum fun j : ℤ ↦ Measure.dirac ((j : ℝ) + U ω, q j ω))).shift t := by
    ext ω; dsimp only [Φ]
    have hadd_m : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
    have hsh1_m : Measurable (fun p : ℝ × ℝ ↦ (p.1 - t, p.2)) :=
      (measurable_fst.sub measurable_const).prodMk measurable_snd
    have hsh2_m : Measurable (fun y : ℝ ↦ y - t) := measurable_id.sub measurable_const
    have heq_f : ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ fun p : ℝ × ℝ ↦ (p.1 - t, p.2)) =
        ((fun y : ℝ ↦ y - t) ∘ fun p : ℝ × ℝ ↦ p.1 + p.2) := by
      ext ⟨x, y⟩; simp [sub_add_eq_add_sub]
    rw [Measure.markedShift_def, Measure.shift_def,
      Measure.map_map hadd_m hsh1_m, Measure.map_map hsh2_m hadd_m, heq_f]
  rw [hshift_comm] at hId0
  have h1 := IdentDistrib.of_ae_eq ((Measure.measurable_shift t).comp hξ_toM).aemeasurable
    (EventuallyEq.symm (hae_eq.mono fun _ hω ↦ congrArg (Measure.shift t) hω))
  have h2 := (IdentDistrib.of_ae_eq hξ_toM.aemeasurable hae_eq.symm).symm
  exact (h1.trans hId0).trans h2

/-! ### 5. Main Theorems: Existence of Weak Limits and Stationary Lattice Matching -/

/-- Relative compactness of the periodic ensembles $(\mu_N)_{N \ge 1}$ in
`ProbabilityMeasure (CountingMeasure ℝ)` yields at least one weak accumulation point $\mu$. -/
theorem exists_weak_limit_periodicEnsembleProb {a β : ℝ} (ha0 : 0 < a) :
    ∃ μ : ProbabilityMeasure (CountingMeasure ℝ),
      MapClusterPt μ atTop
        (fun n : ℕ ↦ periodicEnsembleProb a β ha0 (by omega : 1 ≤ n + 1)) := by
  obtain ⟨μ, _, hμ⟩ := (isCompact_closure_range_periodicEnsembleProb ha0 β).exists_mapClusterPt
    (f := atTop) (tendsto_principal.mpr (Eventually.of_forall fun n ↦
      subset_closure (mem_range_self n)))
  exact ⟨μ, hμ⟩

/-- **Joint Skorokhod coupling and stationary ordered lattice matching**: for fixed $a \in (0,
1)$ and $\beta > 0$,
every weak accumulation point $\mu$ of $(\mu_N)_{N \ge 1}$ admits a subsequence $(N_k)_{k \ge 0}$
and a joint Skorokhod realization $(U_k, q^{(k)}, \xi_k) \to (U, q, \xi)$ on
$(\mathbb{R}, \mathrm{Leb}|_{[0,1)})$ preserving the finite-volume unrooted laws
`jointUnrootedLaw` along the sequence and satisfying all limiting stationarity, strict ordering,
matching, unit-intensity, and moment/tail properties. -/
theorem exists_jointSkorokhod_matching_of_weak_limit {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {μ : ProbabilityMeasure (CountingMeasure ℝ)}
    (hμ : MapClusterPt μ atTop
      (fun n : ℕ ↦ periodicEnsembleProb a β ha0 (by omega : 1 ≤ n + 1))) :
    ∃ (N_seq : ℕ → ℕ) (_ : Tendsto N_seq atTop atTop) (hN2 : ∀ k, 2 ≤ N_seq k)
      (U_seq : ℕ → ℝ → ℝ) (q_seq : ℕ → ℤ → ℝ → ℝ) (ξ_seq : ℕ → ℝ → CountingMeasure ℝ)
      (U : ℝ → ℝ) (q : ℤ → ℝ → ℝ) (ξ : ℝ → CountingMeasure ℝ),
      let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
      (∀ k, Measurable (U_seq k)) ∧ (∀ k ω, U_seq k ω ∈ Ico (0 : ℝ) 1) ∧
      (∀ k j, Measurable (q_seq k j)) ∧ (∀ k, Measurable (ξ_seq k)) ∧
      (∀ k, P₀.map (fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω)) =
        (jointUnrootedLaw a β ha0 (Nat.le_of_succ_le (hN2 k)) :
          Measure (ℝ × (ℤ → ℝ) × CountingMeasure ℝ))) ∧
      Measurable U ∧ (∀ ω, U ω ∈ Ico (0 : ℝ) 1) ∧
      (∀ j : ℤ, Measurable (q j)) ∧ Measurable ξ ∧
      P₀.map ξ = (μ : Measure (CountingMeasure ℝ)) ∧
      (∀ᵐ ω ∂P₀, Tendsto (fun k ↦ U_seq k ω) atTop (𝓝 (U ω))) ∧
      (∀ j : ℤ, ∀ᵐ ω ∂P₀, Tendsto (fun k ↦ q_seq k j ω) atTop (𝓝 (q j ω))) ∧
      (∀ᵐ ω ∂P₀, Tendsto (fun k ↦ ξ_seq k ω) atTop (𝓝 (ξ ω))) ∧
      P₀.map U = uniformUnit ∧
      IndepFun U (fun ω j ↦ q j ω) P₀ ∧
      P₀.map (fun ω j ↦ q (j + 1) ω) = P₀.map (fun ω j ↦ q j ω) ∧
      (∀ᵐ ω ∂P₀, ∀ j : ℤ, 0 < 1 + q (j + 1) ω - q j ω) ∧
      (∀ᵐ ω ∂P₀, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) ∧
      (ξ =ᵐ[P₀] fun ω ↦ matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) ∧
      (∀ᵐ ω ∂P₀, ∀ r : ℝ, (ξ ω : Measure ℝ) {r} ≤ 1) ∧
      (P₀.map ξ).bind CountingMeasure.toMeasure = volume ∧
      (∀ I : Set ℝ, MeasurableSet I → Bornology.IsBounded I →
        ∫ ω, (ξ ω : Measure ℝ).real I ∂P₀ = volume.real I) ∧
      ProbabilityTheory.IsStationaryMeasureLaw
        ((μ : Measure (CountingMeasure ℝ)).map CountingMeasure.toMeasure) ∧
      ProbabilityTheory.IsStationaryRandomMeasure P₀ (fun ω ↦ (ξ ω : Measure ℝ)) ∧
      ProbabilityTheory.IsStationaryMarkedRandomMeasure P₀
        (fun ω ↦ Measure.sum fun j : ℤ ↦ Measure.dirac ((j : ℝ) + U ω, q j ω)) ∧
      Integrable (fun ω ↦ (q 0 ω) ^ 2) P₀ ∧
      ∫ ω, (q 0 ω) ^ 2 ∂P₀ ≤ constC a / β ∧
      (∀ t ≥ 0, P₀.real {ω | t < |q 0 ω|} ≤
        2 * Real.exp (-expTailRate * t / Real.sqrt (constC a / β))) ∧
      Integrable (fun ω ↦ Real.exp
        (expTailRate * |q 0 ω| / (2 * Real.sqrt (constC a / β)))) P₀ ∧
      ∫ ω, Real.exp (expTailRate * |q 0 ω| / (2 * Real.sqrt (constC a / β))) ∂P₀ ≤ 3 := by
  obtain ⟨N_seq, hN_lim, hN2, U_seq, q_seq, ξ_seq, U, q, ξ,
    hU_seq_meas, hU_seq_mem, hq_seq_meas, hξ_seq_meas,
    hU_meas, hU_mem, hq_meas, hξ_meas,
    hjoint, hξ_law, hU_lim, hq_lim, hξ_lim⟩ :=
    exists_jointSkorokhod_of_mapClusterPt ha0 ha1 hβ hμ
  let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P₀ :=
    ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one
  have _ := isProbabilityMeasure_uniformUnit
  set K : ℝ := constC a / β
  have hK_pos : 0 < K := div_pos (constC_pos ha0 ha1) hβ
  set σ : ℝ := Real.sqrt K
  have hm_joint (k : ℕ) :
      Measurable fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω) :=
    (hU_seq_meas k).prodMk ((Measurable.of_eval (hq_seq_meas k)).prodMk (hξ_seq_meas k))
  have hm_unroot (k : ℕ) : Measurable fun z ↦
      (unrootedPhase z, unrootedDisp (N_seq k) z, unrootedMeasure (N_seq k) z) :=
    (measurable_unrootedPhase (N_seq k)).prodMk ((measurable_unrootedDisp (N_seq k)).prodMk
      (measurable_unrootedMeasure (Nat.le_of_succ_le (hN2 k))))
  have hlaw_U_seq (k : ℕ) : P₀.map (U_seq k) = uniformUnit := by
    rw [show P₀.map (U_seq k) = (P₀.map fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω,
        ξ_seq k ω)).map Prod.fst from (Measure.map_map measurable_fst (hm_joint k)).symm,
      hjoint k, toMeasure_jointUnrootedLaw, Measure.map_map measurable_fst (hm_unroot k)]
    exact map_unrootedPhase_unrootingLaw ha0 β (Nat.le_of_succ_le (hN2 k))
  have hlaw_U : P₀.map U = uniformUnit :=
    eq_of_ae_tendsto_of_map_eq hU_seq_meas hU_meas hlaw_U_seq hU_lim
  have hlaw_q_seq (k : ℕ) : P₀.map (fun ω j ↦ q_seq k j ω) =
      (unrootingLaw a β (N_seq k)).map (unrootedDisp (N_seq k)) := by
    rw [show P₀.map (fun ω j ↦ q_seq k j ω) = (P₀.map fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω,
        ξ_seq k ω)).map (Prod.fst ∘ Prod.snd) from
      (Measure.map_map (measurable_fst.comp measurable_snd) (hm_joint k)).symm,
      hjoint k, toMeasure_jointUnrootedLaw,
      Measure.map_map (measurable_fst.comp measurable_snd) (hm_unroot k)]
    rfl
  have hindep_seq (k : ℕ) : IndepFun (U_seq k) (fun ω j ↦ q_seq k j ω) P₀ := by
    have _ := isProbabilityMeasure_unrootingLaw ha0 β (Nat.le_of_succ_le (hN2 k))
    rw [indepFun_iff_map_prod_eq_prod_map_map (hU_seq_meas k).aemeasurable
      (Measurable.of_eval (hq_seq_meas k)).aemeasurable, hlaw_U_seq k, hlaw_q_seq k]
    let pr : ℝ × (ℤ → ℝ) × CountingMeasure ℝ → ℝ × (ℤ → ℝ) := fun p ↦ (p.1, p.2.1)
    have hpr : Measurable pr := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_unrootedPhase (N_seq k)).aemeasurable
      (measurable_unrootedDisp (N_seq k)).aemeasurable).mp
      (indepFun_unrootedPhase_unrootedDisp ha0 β (Nat.le_of_succ_le (hN2 k)))
    rw [map_unrootedPhase_unrootingLaw ha0 β (Nat.le_of_succ_le (hN2 k))] at h2
    rw [show P₀.map (fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω)) =
        (P₀.map fun ω ↦ (U_seq k ω, fun j ↦ q_seq k j ω, ξ_seq k ω)).map pr from
      (Measure.map_map hpr (hm_joint k)).symm,
      hjoint k, toMeasure_jointUnrootedLaw, Measure.map_map hpr (hm_unroot k)]
    exact h2
  have hindep : IndepFun U (fun ω j ↦ q j ω) P₀ :=
    indepFun_of_ae_tendsto_uniform hU_seq_meas (fun k ↦ Measurable.of_eval (hq_seq_meas k))
      hU_meas (Measurable.of_eval hq_meas) hlaw_U_seq hlaw_U hindep_seq hU_lim
      (hq_lim.mono fun _ hω ↦ tendsto_pi_nhds.mpr hω)
  have hq_shift : P₀.map (fun ω j ↦ q (j + 1) ω) = P₀.map (fun ω j ↦ q j ω) := by
    refine map_eq_map_of_ae_tendsto (fun k ↦ Measurable.of_eval fun j ↦ hq_seq_meas k (j + 1))
      (fun k ↦ Measurable.of_eval (hq_seq_meas k))
      (Measurable.of_eval fun j ↦ hq_meas (j + 1)) (Measurable.of_eval hq_meas) (fun k ↦ ?_)
      (hq_lim.mono fun _ hω ↦ tendsto_pi_nhds.mpr fun j ↦ hω (j + 1))
      (hq_lim.mono fun _ hω ↦ tendsto_pi_nhds.mpr hω)
    have hsh1 : (fun ω j ↦ q_seq k (j + 1) ω) = pathShift ∘ fun ω j ↦ q_seq k j ω := by
      ext ω j; simp [pathShift_apply]
    have hsh2 : (fun z j ↦ unrootedDisp (N_seq k) z (j + 1)) =
        pathShift ∘ unrootedDisp (N_seq k) := by
      ext z j; simp [pathShift_apply]
    rw [hsh1, ← Measure.map_map pathShift.measurable (Measurable.of_eval (hq_seq_meas k)),
      hlaw_q_seq k, Measure.map_map pathShift.measurable (measurable_unrootedDisp (N_seq k)),
        ← hsh2]
    exact map_shift_unrootedDisp_unrootingLaw ha0 β (Nat.le_of_succ_le (hN2 k)) 1
  have hq0_seq_law (k : ℕ) : P₀.map (q_seq k 0) =
      (unrootingLaw a β (N_seq k)).map (fun z ↦ unrootedDisp (N_seq k) z 0) :=
    (Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval (hq_seq_meas k))).symm.trans
      (by rw [hlaw_q_seq k, Measure.map_map (measurable_pi_apply 0)
        (measurable_unrootedDisp (N_seq k))]; rfl)
  have hq0_trans (k : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
      (Integrable (fun ω ↦ φ (q_seq k 0 ω)) P₀ ↔
        Integrable (fun z ↦ φ (unrootedDisp (N_seq k) z 0)) (unrootingLaw a β (N_seq k))) ∧
      ∫ ω, φ (q_seq k 0 ω) ∂P₀ =
        ∫ z, φ (unrootedDisp (N_seq k) z 0) ∂(unrootingLaw a β (N_seq k)) :=
    ⟨by change Integrable (φ ∘ q_seq k 0) P₀ ↔
          Integrable (φ ∘ fun z ↦ unrootedDisp (N_seq k) z 0) (unrootingLaw a β (N_seq k))
        rw [← integrable_map_measure hφ.aestronglyMeasurable (hq_seq_meas k 0).aemeasurable,
          hq0_seq_law k, integrable_map_measure hφ.aestronglyMeasurable
            (measurable_unrootedDisp_eval (N_seq k) 0).aemeasurable],
     by rw [← integral_map (hq_seq_meas k 0).aemeasurable hφ.aestronglyMeasurable, hq0_seq_law k,
          integral_map (measurable_unrootedDisp_eval (N_seq k) 0).aemeasurable
            hφ.aestronglyMeasurable]⟩
  have ⟨hq0_sq, hq0_bd⟩ : Integrable (fun ω ↦ (q 0 ω) ^ 2) P₀ ∧ ∫ ω, (q 0 ω) ^ 2 ∂P₀ ≤ K :=
    integrable_sq_and_bound_of_ae_tendsto hK_pos.le (fun k ↦ hq_seq_meas k 0)
      (fun k ↦ (hq0_trans k (continuous_pow 2)).1.mpr (integrable_continuous_comp_unrootedDisp
        ha0 β (Nat.le_of_succ_le (hN2 k)) 0 (continuous_pow 2)))
      (fun k ↦ (hq0_trans k (continuous_pow 2)).2.trans_le
        (integral_sq_unrootedDisp_unrootingLaw_le ha0 ha1 hβ (hN2 k) 0))
      (hq_meas 0) (hq_lim.mono fun _ h ↦ h 0)
  have hq_law_j : ∀ j : ℤ, P₀.map (q j) = P₀.map (q 0) :=
    marginal_eq_of_shift_invariant hq_meas hq_shift
  have hq_sq_all (j : ℤ) : Integrable (fun ω ↦ (q j ω) ^ 2) P₀ ∧ ∫ ω, (q j ω) ^ 2 ∂P₀ ≤ K :=
    ⟨(integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (hq_meas j).aemeasurable).mp (hq_law_j j ▸ (integrable_map_measure
        (continuous_pow 2).aestronglyMeasurable (hq_meas 0).aemeasurable).mpr hq0_sq),
     by rw [← integral_map (hq_meas j).aemeasurable (continuous_pow 2).aestronglyMeasurable,
          hq_law_j j, integral_map (hq_meas 0).aemeasurable
            (continuous_pow 2).aestronglyMeasurable]
        exact hq0_bd⟩
  have hgap_pos : ∀ᵐ ω ∂P₀, ∀ j : ℤ, 0 < 1 + q (j + 1) ω - q j ω :=
    ae_pos_gap_of_tendsto_unrooted ha0 ha1 hβ hN2 hq_seq_meas hq_meas hlaw_q_seq hq_lim
  have hmono : ∀ᵐ ω ∂P₀, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω) :=
    hgap_pos.mono fun ω hω ↦ strictMono_int_of_lt_succ fun j ↦ by
      have hg := hω j; push_cast; linarith
  have hξ_rep : ξ =ᵐ[P₀] fun ω ↦ matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω) :=
    ae_eq_matchingMeasure_of_tendsto ha0 ha1 hβ hN2 hU_seq_meas hU_seq_mem hq_seq_meas hξ_seq_meas
      hU_meas hU_mem hq_meas hjoint (fun j ↦ (hq_sq_all j).1) (fun j ↦ (hq_sq_all j).2)
      hU_lim hq_lim hξ_lim
  have hy_abs := ae_tendsto_abs_atTop_of_sq_integrable hU_meas (hlaw_U.trans uniformUnit_def)
    hq_meas hq_law_j hq0_sq
  have hsimple : ∀ᵐ ω ∂P₀, ∀ r : ℝ, (ξ ω : Measure ℝ) {r} ≤ 1 := by
    filter_upwards [hξ_rep, hy_abs, hmono] with ω hξω hyω hmω r
    rw [hξω]; exact matchingMeasure_singleton_le_one hyω hmω r
  have hbind_vol : (P₀.map ξ).bind CountingMeasure.toMeasure = volume :=
    bind_toMeasure_eq_volume_of_matching hU_meas hlaw_U hq_meas hq_law_j
      (fun j ↦ hindep.comp measurable_id (measurable_pi_apply j)) hq0_sq hξ_meas hξ_rep
  have hint_bdd (I : Set ℝ) (hIm : MeasurableSet I) (hIb : Bornology.IsBounded I) :
      ∫ ω, (ξ ω : Measure ℝ).real I ∂P₀ = volume.real I := by
    obtain ⟨R_I, hR_I⟩ := hIb.subset_ball (0 : ℝ)
    have hvol_fin : volume I < ∞ :=
      (measure_mono (hR_I.trans Metric.ball_subset_closedBall)).trans_lt
        (isCompact_closedBall (0 : ℝ) R_I).measure_lt_top
    have hm_eval : Measurable fun η : CountingMeasure ℝ ↦ (η : Measure ℝ) I :=
      (Measure.measurable_coe hIm).comp CountingMeasure.measurable_toMeasure
    have hlin : ∫⁻ ω, (ξ ω : Measure ℝ) I ∂P₀ = volume I := by
      rw [← lintegral_map hm_eval hξ_meas,
        ← Measure.bind_apply hIm CountingMeasure.measurable_toMeasure.aemeasurable, hbind_vol]
    have hae_fin : ∀ᵐ ω ∂P₀, ENNReal.ofReal ((ξ ω : Measure ℝ) I).toReal = (ξ ω : Measure ℝ) I :=
      (ae_lt_top (hm_eval.comp hξ_meas) (hlin ▸ hvol_fin.ne)).mono fun _ h ↦
        ENNReal.ofReal_toReal h.ne
    rw [show (∫ ω, (ξ ω : Measure ℝ).real I ∂P₀) = ∫ ω, ((ξ ω : Measure ℝ) I).toReal ∂P₀ from rfl,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (show AEStronglyMeasurable (fun ω ↦ ((ξ ω : Measure ℝ) I).toReal) P₀ from
          (ENNReal.measurable_toReal.comp (hm_eval.comp hξ_meas)).aestronglyMeasurable),
      lintegral_congr_ae hae_fin, hlin, measureReal_def]
  have hstat_rm := isStationaryRandomMeasure_of_matching hU_meas hlaw_U hq_meas hq_shift hindep
    hq0_sq hξ_meas hξ_rep
  have hstat_law : ProbabilityTheory.IsStationaryMeasureLaw
      ((μ : Measure (CountingMeasure ℝ)).map CountingMeasure.toMeasure) := by
    rw [← hξ_law, Measure.map_map CountingMeasure.measurable_toMeasure hξ_meas]
    exact hstat_rm.isStationaryMeasureLaw_map
  have hstat_marked :=
    isStationaryMarkedRandomMeasure_matching hU_meas hlaw_U hq_meas hq_shift hindep
  have htail (t : ℝ) (ht : 0 ≤ t) :
      P₀.real {ω | t < |q 0 ω|} ≤ 2 * Real.exp (-expTailRate * t / σ) :=
    prob_abs_gt_le_of_ae_tendsto (fun k ↦ hq_seq_meas k 0) (hq_meas 0)
      (hq_lim.mono fun _ h ↦ h 0) (by positivity) fun k ↦ by
        have hS_op : MeasurableSet {x : ℝ | t < |x|} :=
          (isOpen_lt continuous_const continuous_abs).measurableSet
        rw [measureReal_def, show {ω | t < |q_seq k 0 ω|} = (q_seq k 0) ⁻¹' {x | t < |x|} from rfl,
          ← Measure.map_apply (hq_seq_meas k 0) hS_op, hq0_seq_law k,
          Measure.map_apply (measurable_unrootedDisp_eval (N_seq k) 0) hS_op, ← measureReal_def]
        exact prob_abs_unrootedDisp_gt_le ha0 ha1 hβ (hN2 k) 0 ht
  let ψ_mgf : ℝ → ℝ := fun x ↦ Real.exp (expTailRate / (2 * σ) * |x|)
  have hψ_cont : Continuous ψ_mgf := Real.continuous_exp.comp (continuous_const.mul continuous_abs)
  have hψ_eq (x : ℝ) : ψ_mgf x = Real.exp (expTailRate * |x| / (2 * Real.sqrt (constC a / β))) := by
    dsimp [ψ_mgf, σ, K]; ring_nf
  have ⟨hmgf_int, hmgf_le⟩ := integrable_and_integral_exp_abs_le_of_ae_tendsto
    (fun k ↦ hq_seq_meas k 0) (hq_meas 0) (hq_lim.mono fun _ h ↦ h 0)
    (c := expTailRate / (2 * σ)) (C := 3) (by norm_num)
    (fun k ↦ (hq0_trans k hψ_cont).1.mpr ((integrable_exp_abs_unrootedDisp_unrootingLaw ha0 β
      (Nat.le_of_succ_le (hN2 k)) 0).congr (Eventually.of_forall fun z ↦ (hψ_eq _).symm)))
    (fun k ↦ (hq0_trans k hψ_cont).2.trans_le ((integral_congr_ae (Eventually.of_forall fun z ↦
      hψ_eq (unrootedDisp (N_seq k) z 0))).trans_le
      (integral_exp_abs_unrootedDisp_unrootingLaw_le ha0 ha1 hβ (hN2 k) 0)))
  refine ⟨N_seq, hN_lim, hN2, U_seq, q_seq, ξ_seq, U, q, ξ,
    hU_seq_meas, hU_seq_mem, hq_seq_meas, hξ_seq_meas, hjoint,
    hU_meas, hU_mem, hq_meas, hξ_meas, hξ_law, hU_lim, (fun j ↦ hq_lim.mono fun _ h ↦ h j),
    hξ_lim, hlaw_U, hindep, hq_shift, hgap_pos, hmono, hξ_rep, hsimple, hbind_vol, hint_bdd,
    hstat_law, hstat_rm, hstat_marked, hq0_sq, hq0_bd, htail,
    hmgf_int.congr (Eventually.of_forall fun ω ↦ hψ_eq (q 0 ω)),
    (integral_congr_ae (Eventually.of_forall fun ω ↦ (hψ_eq (q 0 ω)).symm)).trans_le hmgf_le⟩

/-- **Ordered lattice matching in the thermodynamic limit**: for fixed $a \in (0, 1)$ and $\beta
> 0$,
every weak accumulation point $\mu$ of $(\mu_N)_{N \ge 1}$ in
`ProbabilityMeasure (CountingMeasure ℝ)` is realized on $(\mathbb{R}, \mathrm{Leb}|_{[0,1)})$ as a
simple stationary unit-intensity point process $\xi = \sum_{j \in \mathbb{Z}} \delta_{j + U + q_j}$
with $U \sim \mathrm{Unif}[0,1)$ independent of the $\mathbb{Z}$-stationary displacement field
$(q_j)$, almost-sure strict ordering $1 + q_{j+1} - q_j > 0$, stationary matching
$j + U \mapsto j + U + q_j$, and uniform second-moment, exponential-tail, and MGF bounds. -/
theorem ordered_lattice_matching_of_weak_limit {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {μ : ProbabilityMeasure (CountingMeasure ℝ)}
    (hμ : MapClusterPt μ atTop
      (fun n : ℕ ↦ periodicEnsembleProb a β ha0 (by omega : 1 ≤ n + 1))) :
    ∃ (U : ℝ → ℝ) (q : ℤ → ℝ → ℝ) (ξ : ℝ → CountingMeasure ℝ),
      let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
      Measurable U ∧ (∀ ω, U ω ∈ Ico (0 : ℝ) 1) ∧
      (∀ j : ℤ, Measurable (q j)) ∧ Measurable ξ ∧
      P₀.map ξ = (μ : Measure (CountingMeasure ℝ)) ∧
      P₀.map U = uniformUnit ∧
      IndepFun U (fun ω j ↦ q j ω) P₀ ∧
      P₀.map (fun ω j ↦ q (j + 1) ω) = P₀.map (fun ω j ↦ q j ω) ∧
      (∀ᵐ ω ∂P₀, ∀ j : ℤ, 0 < 1 + q (j + 1) ω - q j ω) ∧
      (∀ᵐ ω ∂P₀, StrictMono (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) ∧
      (ξ =ᵐ[P₀] fun ω ↦ matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω)) ∧
      (∀ᵐ ω ∂P₀, ∀ r : ℝ, (ξ ω : Measure ℝ) {r} ≤ 1) ∧
      (P₀.map ξ).bind CountingMeasure.toMeasure = volume ∧
      (∀ I : Set ℝ, MeasurableSet I → Bornology.IsBounded I →
        ∫ ω, (ξ ω : Measure ℝ).real I ∂P₀ = volume.real I) ∧
      ProbabilityTheory.IsStationaryMeasureLaw
        ((μ : Measure (CountingMeasure ℝ)).map CountingMeasure.toMeasure) ∧
      ProbabilityTheory.IsStationaryRandomMeasure P₀ (fun ω ↦ (ξ ω : Measure ℝ)) ∧
      ProbabilityTheory.IsStationaryMarkedRandomMeasure P₀
        (fun ω ↦ Measure.sum fun j : ℤ ↦ Measure.dirac ((j : ℝ) + U ω, q j ω)) ∧
      Integrable (fun ω ↦ (q 0 ω) ^ 2) P₀ ∧
      ∫ ω, (q 0 ω) ^ 2 ∂P₀ ≤ constC a / β ∧
      (∀ t ≥ 0, P₀.real {ω | t < |q 0 ω|} ≤
        2 * Real.exp (-expTailRate * t / Real.sqrt (constC a / β))) ∧
      Integrable (fun ω ↦ Real.exp
        (expTailRate * |q 0 ω| / (2 * Real.sqrt (constC a / β)))) P₀ ∧
      ∫ ω, Real.exp (expTailRate * |q 0 ω| / (2 * Real.sqrt (constC a / β))) ∂P₀ ≤ 3 := by
  obtain ⟨_, _, _, _, _, _, U, q, ξ, _, _, _, _, _, hU_m, hU_mem, hq_m, hξ_m, hξ_l, _, _, _,
    hrest⟩ := exists_jointSkorokhod_matching_of_weak_limit ha0 ha1 hβ hμ
  exact ⟨U, q, ξ, hU_m, hU_mem, hq_m, hξ_m, hξ_l, hrest⟩

end Papers.arxiv_2609_28503
