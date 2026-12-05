module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.TimeLiftSetup
public import Papers.arxiv_2606_26065.TimeLiftStateBounds

import Papers.arxiv_2606_26065.TimeChaining

/-!
# Canonical Continuous-Time Dyadic Block Modifications (`decoupledBlockPath`, `wickBlockPath`)

Constructs the `(p, ε)`-independent canonical continuous-time centered dyadic block processes
`decoupledBlockCompactPath`, `decoupledBlockPath`, `wickBlockCompactPath`, and `wickBlockPath`
via `TimeLiftStateBounds` and two-parameter Banach-valued chaining (`TimeChaining`).

## Source correspondence

Supports Section 3.1 (`\label{thm:block}`, `\eqref{eq:block-bound}`, `\eqref{eq:fixed-block-conv}`)
of `zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set
open TopologicalSpace (SeparableSpace)

namespace Papers.arxiv_2606_26065

/-! ### 3. Canonical Continuous-Time Block Modifications -/

lemma exists_chaining_on_submodule_full {T θc p0 R0 R1 : ℝ} (hT : 0 ≤ T)
    (hp0 : 2 ≤ p0) (hθ : 0 < θc) (hgt : 4 / θc < p0) (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (ℝ × ℝ) → Ω → ↥S}
    (hmem : ∀ u ∈ TimeSimplex T, MemLp (X u) (ENNReal.ofReal p0) P)
    (hbd : ∀ u ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦ ‖X u ω‖) (ENNReal.ofReal p0) P).toReal ≤ R0)
    (hinc : ∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦ ‖X u ω - X v ω‖) (ENNReal.ofReal p0) P).toReal ≤
        R1 * simplexDist u v ^ θc) :
    ∃ Y : Ω → C(↥(TimeSimplex T), ↥S),
      AEStronglyMeasurable Y P ∧
      (∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P, Y ω ⟨u, hu⟩ = X u ω) ∧
      (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 → MemLp Y (ENNReal.ofReal p) P) ∧
      (∀ {p : ℝ}, 2 ≤ p → p ≤ p0 →
        (eLpNorm (fun ω ↦ ‖Y ω‖) (ENNReal.ofReal p) P).toReal ≤
          timeChainingConst T p0 θc * (R0 + R1)) := by
  have _ : CompleteSpace ↥S := hS.completeSpace_coe
  have hch := twoParam_banach_chaining_of_memLp hT hp0 hθ hgt hR0 hR1 hmem hbd hinc
  exact ⟨hch.choose, hch.choose_spec.1, hch.choose_spec.2.1,
    hch.choose_spec.2.2.1, hch.choose_spec.2.2.2⟩

lemma opPath_eLpNorm_of_canon {d : ℕ} {T p M : ℝ} (hT : 0 ≤ T) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {Y_canon Y_r : Ω → C(↥(TimeSimplex T),
      ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))}
    (hYc_meas : AEStronglyMeasurable Y_canon P)
    (h_pt : ∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P, Y_canon ω ⟨u, hu⟩ = Y_r ω ⟨u, hu⟩)
    (hYr_mem : MemLp Y_r (ENNReal.ofReal p) P)
    (hYr_bd : (eLpNorm (fun ω ↦ ‖Y_r ω‖) (ENNReal.ofReal p) P).toReal ≤ M) :
    MemLp (fun ω ↦ compactPathToOpPath (Y_canon ω)) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ ‖compactPathToOpPath (Y_canon ω)‖)
        (ENNReal.ofReal p) P).toReal ≤ M := by
  have h_ae : Y_canon =ᵐ[P] Y_r := continuousModification_ae_eq_of_pointwise_ae hT h_pt
  have hYc_mem : MemLp Y_canon (ENNReal.ofReal p) P := hYr_mem.ae_eq h_ae.symm
  have hOp_meas : AEStronglyMeasurable (fun ω ↦ compactPathToOpPath (Y_canon ω)) P :=
    continuous_compactPathToOpPath.comp_aestronglyMeasurable hYc_meas
  have h_enorm : eLpNorm (fun ω ↦ compactPathToOpPath (Y_canon ω)) (ENNReal.ofReal p) P =
      eLpNorm Y_canon (ENNReal.ofReal p) P :=
    (eLpNorm_norm _ hOp_meas).symm.trans
      ((eLpNorm_congr_ae (Eventually.of_forall fun ω ↦
        norm_compactPathToOpPath_eq (Y_canon ω))).trans
        (eLpNorm_norm Y_canon hYc_meas))
  refine ⟨by rw [MemLp, h_enorm]; exact hYc_mem.eLpNorm_lt_top, ?_⟩
  have h_eq_ae : (fun ω ↦ ‖compactPathToOpPath (Y_canon ω)‖) =ᵐ[P] fun ω ↦ ‖Y_r ω‖ :=
    h_ae.mono fun ω hω ↦ by simp only [norm_compactPathToOpPath_eq, hω]
  rwa [eLpNorm_congr_ae h_eq_ae]

lemma opPath_zero_of_pointwise_eLpNorm_zero {d : ℕ} {T p0 p : ℝ} (hT : 0 ≤ T)
    (hp0 : 0 < p0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y_canon : Ω → C(↥(TimeSimplex T),
      ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))}
    {X : (ℝ × ℝ) → Ω → ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))}
    (_hYc_meas : AEStronglyMeasurable Y_canon P)
    (h_pt : ∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P, Y_canon ω ⟨u, hu⟩ = X u ω)
    (hX_mem : ∀ u ∈ TimeSimplex T, MemLp (X u) (ENNReal.ofReal p0) P)
    (hX_zero : ∀ u ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦ ‖X u ω‖) (ENNReal.ofReal p0) P).toReal ≤ 0) :
    MemLp (fun ω ↦ compactPathToOpPath (Y_canon ω)) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦ ‖compactPathToOpPath (Y_canon ω)‖)
        (ENNReal.ofReal p) P).toReal ≤ 0 := by
  have hpt0 : ∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P,
      Y_canon ω ⟨u, hu⟩ =
        (0 : C(↥(TimeSimplex T),
          ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))) ⟨u, hu⟩ := by
    intro u hu
    have hto0 : (eLpNorm (X u) (ENNReal.ofReal p0) P).toReal = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      rw [← eLpNorm_norm _ (hX_mem u hu).aestronglyMeasurable]
      exact hX_zero u hu
    have heLp0 : eLpNorm (X u) (ENNReal.ofReal p0) P = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hto0).resolve_right (hX_mem u hu).eLpNorm_ne_top
    have hXae : X u =ᵐ[P] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.mpr hp0)).mp heLp0
    filter_upwards [h_pt u hu, hXae] with ω h1 h2
    exact h1.trans h2
  have hYae : Y_canon =ᵐ[P] 0 := continuousModification_ae_eq_of_pointwise_ae hT hpt0
  have hOp_ae : (fun ω ↦ compactPathToOpPath (Y_canon ω)) =ᵐ[P] 0 :=
    hYae.mono fun ω hω ↦ by
      simp only [Pi.zero_apply] at hω ⊢
      rw [hω, compactPathToOpPath_zero]
  refine ⟨(MemLp.zero : MemLp (0 : Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
      (ENNReal.ofReal p) P).ae_eq hOp_ae.symm, ?_⟩
  have hnorm_ae : (fun ω ↦ ‖compactPathToOpPath (Y_canon ω)‖) =ᵐ[P] 0 :=
    hOp_ae.mono fun ω hω ↦ by simp only [Pi.zero_apply] at hω ⊢; rw [hω, norm_zero]
  rw [eLpNorm_congr_ae hnorm_ae, eLpNorm_zero, ENNReal.toReal_zero]

private lemma exists_chaining_on_submodule {T θc p0 R0 R1 : ℝ} (hT : 0 ≤ T)
    (hp0 : 2 ≤ p0) (hθ : 0 < θc) (hgt : 4 / θc < p0) (hR0 : 0 ≤ R0) (hR1 : 0 ≤ R1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (ℝ × ℝ) → Ω → ↥S}
    (hmem : ∀ u ∈ TimeSimplex T, MemLp (X u) (ENNReal.ofReal p0) P)
    (hbd : ∀ u ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦ ‖X u ω‖) (ENNReal.ofReal p0) P).toReal ≤ R0)
    (hinc : ∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦ ‖X u ω - X v ω‖) (ENNReal.ofReal p0) P).toReal ≤
        R1 * simplexDist u v ^ θc) :
    ∃ Y : Ω → C(↥(TimeSimplex T), ↥S),
      AEStronglyMeasurable Y P ∧
      (∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P, Y ω ⟨u, hu⟩ = X u ω) := by
  have hch := exists_chaining_on_submodule_full hT hp0 hθ hgt hR0 hR1 S hS hmem hbd hinc
  exact ⟨hch.choose, hch.choose_spec.1, hch.choose_spec.2.1⟩

private lemma statePullback_chain_witness_decoupled {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    ∃ Y : Ω → C(↥(TimeSimplex T),
        ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))),
      AEStronglyMeasurable Y P ∧
      (∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P,
        Y ω ⟨u, hu⟩ = stateDecoupledX hW1 hW2 hindep st u ω) := by
  have _ := hW1.isProbabilityMeasure
  let θc : ℝ := min ass.theta0 1
  have hθc_pos : 0 < θc := lt_min ass.htheta0_pos zero_lt_one
  have hθc_le0 : θc ≤ ass.theta0 := min_le_left _ _
  let p0 : ℝ := 4 / θc + 1
  have hp0_gt : 4 / θc < p0 := lt_add_one _
  have hp0_ge2 : 2 ≤ p0 := by
    have h4 : 4 ≤ 4 / θc := (le_div_iff₀ hθc_pos).mpr (by linarith [min_le_right ass.theta0 1])
    dsimp [p0]; linarith
  have hbds := stateDecoupledX_bounds hW1 hW2 hindep M ass
    (Λ₁ := stateΛr st) (Λ₂ := stateΛt st) (jN := jN) (jQ := jQ) (jM := jM)
    hθc_pos hθc_le0 hp0_ge2 le_rfl
  let Cflat := stateBlockCflat M
  have hCflat := stateBlockCflat_nonneg M
  have hmem := hbds.1
  have hbd := hbds.2.1
  have hinc := hbds.2.2
  have hsk_nn : 0 ≤ M.sk.const := by
    rw [SoftIncidenceKernel.const_def]
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
  have hflat_nn : 0 ≤ dyadicFlatScale d p0 jN jQ jM := by
    rw [dyadicFlatScale_apply]
    have := (dyadicScale_pos jN).le; have := (dyadicScale_pos jQ).le
    have := (dyadicScale_pos jM).le; positivity
  have hp0_nn : 0 ≤ p0 := by linarith
  have hR0_nn : 0 ≤ 32 * p0 * Cflat * M.C_m * M.C_S ^ 2 *
      M.sk.const * M.gEnv jN * dyadicFlatScale d p0 jN jQ jM :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) hp0_nn) hCflat) M.hC_m_nonneg) (sq_nonneg _)) hsk_nn)
      (M.gEnv_pos jN).le) hflat_nn
  have hCS_comb : 0 ≤ M.C_S ^ 2 + 2 * M.C_m * M.C_S :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) M.hC_m_nonneg) M.hC_S_nonneg)
  have hΘ_pow : 0 ≤ (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θc :=
    Real.rpow_nonneg
      (by linarith [ass.hTheta0_nonneg jN, ass.hTheta1_nonneg jN, ass.hTheta2_nonneg jN]) θc
  have hR1_nn : 0 ≤ 32 * p0 * Cflat * ass.C_theta θc * (M.C_S ^ 2 + 2 * M.C_m * M.C_S) *
      M.sk.const * M.gEnv jN * (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θc *
      dyadicFlatScale d p0 jN jQ jM :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) hp0_nn) hCflat) (ass.hC_theta_nonneg θc)) hCS_comb) hsk_nn)
      (M.gEnv_pos jN).le) hΘ_pow) hflat_nn
  have hch := exists_chaining_on_submodule M.hT hp0_ge2 hθc_pos hp0_gt hR0_nn hR1_nn
    (compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))
    isClosed_setOfPred_isCompactOperator hmem hbd hinc
  refine ⟨hch.choose, hch.choose_spec.1, fun u hu ↦ ?_⟩
  filter_upwards [hch.choose_spec.2 u hu] with ω hω
  exact hω.trans (congrArg (fun s ↦ stateDecoupledX hW1 hW2 hindep s u ω)
    (state_eq_pairStateOfModel st).symm)

private lemma statePullback_chain_witness_wick {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    ∃ Y : Ω → C(↥(TimeSimplex T),
        ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))),
      AEStronglyMeasurable Y P ∧
      (∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P,
        Y ω ⟨u, hu⟩ = stateWickX hW st u ω) := by
  have _ := hW.isProbabilityMeasure
  let θc : ℝ := min ass.theta0 1
  have hθc_pos : 0 < θc := lt_min ass.htheta0_pos zero_lt_one
  have hθc_le0 : θc ≤ ass.theta0 := min_le_left _ _
  let p0 : ℝ := 4 / θc + 1
  have hp0_gt : 4 / θc < p0 := lt_add_one _
  have hp0_ge2 : 2 ≤ p0 := by
    have h4 : 4 ≤ 4 / θc := (le_div_iff₀ hθc_pos).mpr (by linarith [min_le_right ass.theta0 1])
    dsimp [p0]; linarith
  have hbds := stateWickX_bounds hW M ass
    (Λ₁ := stateΛr st) (Λ₂ := stateΛt st) (jN := jN) (jQ := jQ) (jM := jM)
    hθc_pos hθc_le0 hp0_ge2 le_rfl
  let Cflat := stateBlockCflat M
  have hCflat := stateBlockCflat_nonneg M
  have hmem := hbds.1
  have hbd := hbds.2.1
  have hinc := hbds.2.2
  have hsk_nn : 0 ≤ M.sk.const := by
    rw [SoftIncidenceKernel.const_def]
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
  have hflat_nn : 0 ≤ dyadicFlatScale d p0 jN jQ jM := by
    rw [dyadicFlatScale_apply]
    have := (dyadicScale_pos jN).le; have := (dyadicScale_pos jQ).le
    have := (dyadicScale_pos jM).le; positivity
  have hp0_nn : 0 ≤ p0 := by linarith
  have hR0_nn : 0 ≤ 64 * p0 * Cflat * M.C_m * M.C_S ^ 2 *
      M.sk.const * M.gEnv jN * dyadicFlatScale d p0 jN jQ jM :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) hp0_nn) hCflat) M.hC_m_nonneg) (sq_nonneg _)) hsk_nn)
      (M.gEnv_pos jN).le) hflat_nn
  have hCS_comb : 0 ≤ M.C_S ^ 2 + 2 * M.C_m * M.C_S :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) M.hC_m_nonneg) M.hC_S_nonneg)
  have hΘ_pow : 0 ≤ (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θc :=
    Real.rpow_nonneg
      (by linarith [ass.hTheta0_nonneg jN, ass.hTheta1_nonneg jN, ass.hTheta2_nonneg jN]) θc
  have hR1_nn : 0 ≤ 64 * p0 * Cflat * ass.C_theta θc * (M.C_S ^ 2 + 2 * M.C_m * M.C_S) *
      M.sk.const * M.gEnv jN * (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θc *
      dyadicFlatScale d p0 jN jQ jM :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) hp0_nn) hCflat) (ass.hC_theta_nonneg θc)) hCS_comb) hsk_nn)
      (M.gEnv_pos jN).le) hΘ_pow) hflat_nn
  have hch := exists_chaining_on_submodule M.hT hp0_ge2 hθc_pos hp0_gt hR0_nn hR1_nn
    (compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))
    isClosed_setOfPred_isCompactOperator hmem hbd hinc
  refine ⟨hch.choose, hch.choose_spec.1, fun u hu ↦ ?_⟩
  filter_upwards [hch.choose_spec.2 u hu] with ω hω
  exact hω.trans (congrArg (fun s ↦ stateWickX hW s u ω) (state_eq_pairStateOfModel st).symm)

/-- Canonical `(p, ε)`-independent compact-operator continuous path associated with a
`CutoffBlockState` in the decoupled case. -/
def canonDecoupledCompactPath {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    Ω → C(↥(TimeSimplex T), ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))) :=
  Classical.choose (statePullback_chain_witness_decoupled hW1 hW2 hindep M ass jN jQ jM st)

/-- Canonical `(p, ε)`-independent bounded-operator continuous path associated with a
`CutoffBlockState` in the decoupled case. -/
def canonDecoupledOpPath {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) (ω : Ω) :
    C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) :=
  compactPathToOpPath (canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM st ω)

lemma aestronglyMeasurable_canonDecoupledCompactPath {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    AEStronglyMeasurable (canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM st) P :=
  (Classical.choose_spec
    (statePullback_chain_witness_decoupled hW1 hW2 hindep M ass jN jQ jM st)).1

lemma canonDecoupledCompactPath_ae_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    ∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P,
      canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM st ω ⟨u, hu⟩ =
        stateDecoupledX hW1 hW2 hindep st u ω :=
  (Classical.choose_spec
    (statePullback_chain_witness_decoupled hW1 hW2 hindep M ass jN jQ jM st)).2

/-- Canonical `(p, ε)`-independent compact-operator continuous path associated with a
`CutoffBlockState` in the same-family Wick-centered case. -/
def canonWickCompactPath {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    Ω → C(↥(TimeSimplex T), ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))) :=
  Classical.choose (statePullback_chain_witness_wick hW M ass jN jQ jM st)

/-- Canonical `(p, ε)`-independent bounded-operator continuous path associated with a
`CutoffBlockState` in the same-family Wick-centered case. -/
def canonWickOpPath {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) (ω : Ω) :
    C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) :=
  compactPathToOpPath (canonWickCompactPath hW M ass jN jQ jM st ω)

lemma aestronglyMeasurable_canonWickCompactPath {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    AEStronglyMeasurable (canonWickCompactPath hW M ass jN jQ jM st) P :=
  (Classical.choose_spec (statePullback_chain_witness_wick hW M ass jN jQ jM st)).1

lemma canonWickCompactPath_ae_eq {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    ∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P,
      canonWickCompactPath hW M ass jN jQ jM st ω ⟨u, hu⟩ =
        stateWickX hW st u ω :=
  (Classical.choose_spec (statePullback_chain_witness_wick hW M ass jN jQ jM st)).2

/-- Canonical `(p, ε)`-independent centered dyadic block `B^∘_{Λ,N,Q,M}` valued in
`C(Δ_T; 𝒦(L²_q, L²_n))` in the decoupled second-chaos case. -/
def decoupledBlockCompactPath {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    Ω → C(↥(TimeSimplex T), ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))) :=
  canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM (stateOfModel M Λ jN jQ jM)

/-- Canonical `(p, ε)`-independent centered dyadic block `B^∘_{Λ,N,Q,M}` valued in
`C(Δ_T; 𝔏(L²_q, L²_n))` in the decoupled second-chaos case. -/
def decoupledBlockPath {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (ω : Ω) :
    C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) :=
  compactPathToOpPath (decoupledBlockCompactPath hW1 hW2 hindep M ass Λ jN jQ jM ω)

/-- Canonical `(p, ε)`-independent centered dyadic block `B^∘_{Λ,N,Q,M}` valued in
`C(Δ_T; 𝒦(L²_q, L²_n))` in the same-family Wick-centered case. -/
def wickBlockCompactPath {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    Ω → C(↥(TimeSimplex T), ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))) :=
  canonWickCompactPath hW M ass jN jQ jM (stateOfModel M Λ jN jQ jM)

/-- Canonical `(p, ε)`-independent centered dyadic block `B^∘_{Λ,N,Q,M}` valued in
`C(Δ_T; 𝔏(L²_q, L²_n))` in the same-family Wick-centered case. -/
def wickBlockPath {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (ω : Ω) :
    C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) :=
  compactPathToOpPath (wickBlockCompactPath hW M ass Λ jN jQ jM ω)

lemma aestronglyMeasurable_decoupledBlockPath {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    AEStronglyMeasurable (decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM) P :=
  continuous_compactPathToOpPath.comp_aestronglyMeasurable
    (aestronglyMeasurable_canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM _)

lemma aestronglyMeasurable_wickBlockPath {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    AEStronglyMeasurable (wickBlockPath hW M ass Λ jN jQ jM) P :=
  continuous_compactPathToOpPath.comp_aestronglyMeasurable
    (aestronglyMeasurable_canonWickCompactPath hW M ass jN jQ jM _)

lemma aestronglyMeasurable_canonDecoupledOpPath {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    AEStronglyMeasurable (canonDecoupledOpPath hW1 hW2 hindep M ass jN jQ jM st) P :=
  continuous_compactPathToOpPath.comp_aestronglyMeasurable
    (aestronglyMeasurable_canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM st)

lemma aestronglyMeasurable_canonWickOpPath {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    AEStronglyMeasurable (canonWickOpPath hW M ass jN jQ jM st) P :=
  continuous_compactPathToOpPath.comp_aestronglyMeasurable
    (aestronglyMeasurable_canonWickCompactPath hW M ass jN jQ jM st)

@[simp]
lemma norm_canonDecoupledOpPath_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) (ω : Ω) :
    ‖canonDecoupledOpPath hW1 hW2 hindep M ass jN jQ jM st ω‖ =
      ‖canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM st ω‖ := by
  unfold canonDecoupledOpPath; exact norm_compactPathToOpPath_eq _

@[simp]
lemma norm_canonWickOpPath_eq {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) (ω : Ω) :
    ‖canonWickOpPath hW M ass jN jQ jM st ω‖ =
      ‖canonWickCompactPath hW M ass jN jQ jM st ω‖ := by
  unfold canonWickOpPath; exact norm_compactPathToOpPath_eq _

lemma canonDecoupledOpPath_ae_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    ∀ᵐ ω ∂P,
      canonDecoupledOpPath hW1 hW2 hindep M ass jN jQ jM st ω u =
        (stateDecoupledX hW1 hW2 hindep st u.1 ω : L2Freq d →L[ℝ] L2Freq d) := by
  filter_upwards [canonDecoupledCompactPath_ae_eq hW1 hW2 hindep M ass jN jQ jM st u.1 u.2] with
    ω hω
  unfold canonDecoupledOpPath; simpa using congrArg Subtype.val hω

lemma canonWickOpPath_ae_eq {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    ∀ᵐ ω ∂P,
      canonWickOpPath hW M ass jN jQ jM st ω u =
        (stateWickX hW st u.1 ω : L2Freq d →L[ℝ] L2Freq d) := by
  filter_upwards [canonWickCompactPath_ae_eq hW M ass jN jQ jM st u.1 u.2] with ω hω
  unfold canonWickOpPath; simpa using congrArg Subtype.val hω

lemma decoupledBlockPath_def {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM =
      canonDecoupledOpPath hW1 hW2 hindep M ass jN jQ jM (stateOfModel M Λ jN jQ jM) := by
  unfold decoupledBlockPath decoupledBlockCompactPath canonDecoupledOpPath; rfl

lemma wickBlockPath_def {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    wickBlockPath hW M ass Λ jN jQ jM =
      canonWickOpPath hW M ass jN jQ jM (stateOfModel M Λ jN jQ jM) := by
  unfold wickBlockPath wickBlockCompactPath canonWickOpPath; rfl

lemma decoupledBlockPath_ae_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ↥(TimeSimplex T)) :
    ∀ᵐ ω ∂P,
      decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω u =
        (stateDecoupledX hW1 hW2 hindep (stateOfModel M Λ jN jQ jM) u.1 ω :
          L2Freq d →L[ℝ] L2Freq d) := by
  filter_upwards [canonDecoupledCompactPath_ae_eq hW1 hW2 hindep M ass jN jQ jM
    (stateOfModel M Λ jN jQ jM) u.1 u.2] with ω hω
  rw [decoupledBlockPath, compactPathToOpPath_apply]
  exact congrArg Subtype.val hω

lemma wickBlockPath_ae_eq {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ↥(TimeSimplex T)) :
    ∀ᵐ ω ∂P,
      wickBlockPath hW M ass Λ jN jQ jM ω u =
        (stateWickX hW (stateOfModel M Λ jN jQ jM) u.1 ω : L2Freq d →L[ℝ] L2Freq d) := by
  filter_upwards [canonWickCompactPath_ae_eq hW M ass jN jQ jM
    (stateOfModel M Λ jN jQ jM) u.1 u.2] with ω hω
  rw [wickBlockPath, compactPathToOpPath_apply]
  exact congrArg Subtype.val hω

lemma decoupledBlockPath_eq_of_state_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    {Λ Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ}
    (hrho : (rhoGalerkin1 M.cs M.gm Λ jN, rhoGalerkin2 M.cs M.gm Λ jN) =
      (rhoGalerkin1 M.cs M.gm Λ₁ jN, rhoGalerkin2 M.cs M.gm Λ₁ jN))
    (htime : blockTimeTriple M Λ jN jQ jM = blockTimeTriple M Λ₂ jN jQ jM) :
    decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM =
      canonDecoupledOpPath hW1 hW2 hindep M ass jN jQ jM
        (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) := by
  have heq := stateOfModel_eq_pairStateOfModel_of_eq M hrho htime
  funext ω
  simp only [decoupledBlockPath, decoupledBlockCompactPath, canonDecoupledOpPath, heq]

lemma wickBlockPath_eq_of_state_eq {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    {Λ Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ}
    (hrho : (rhoGalerkin1 M.cs M.gm Λ jN, rhoGalerkin2 M.cs M.gm Λ jN) =
      (rhoGalerkin1 M.cs M.gm Λ₁ jN, rhoGalerkin2 M.cs M.gm Λ₁ jN))
    (htime : blockTimeTriple M Λ jN jQ jM = blockTimeTriple M Λ₂ jN jQ jM) :
    wickBlockPath hW M ass Λ jN jQ jM =
      canonWickOpPath hW M ass jN jQ jM (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) := by
  have heq := stateOfModel_eq_pairStateOfModel_of_eq M hrho htime
  funext ω
  simp only [wickBlockPath, wickBlockCompactPath, canonWickOpPath, heq]

lemma canonDecoupledOpPath_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    canonDecoupledOpPath hW1 hW2 hindep M ass jN jQ jM st =
      fun ω ↦ compactPathToOpPath
        (canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM st ω) := by
  funext ω; unfold canonDecoupledOpPath; rfl

lemma canonWickOpPath_eq {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (st : CutoffBlockState M jN jQ jM) :
    canonWickOpPath hW M ass jN jQ jM st =
      fun ω ↦ compactPathToOpPath (canonWickCompactPath hW M ass jN jQ jM st ω) := by
  funext ω; unfold canonWickOpPath; rfl

lemma aestronglyMeasurable_decoupledBlockCompactPath {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    AEStronglyMeasurable (decoupledBlockCompactPath hW1 hW2 hindep M ass Λ jN jQ jM) P :=
  aestronglyMeasurable_canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM _

lemma aestronglyMeasurable_wickBlockCompactPath {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    AEStronglyMeasurable (wickBlockCompactPath hW M ass Λ jN jQ jM) P :=
  aestronglyMeasurable_canonWickCompactPath hW M ass jN jQ jM _

lemma decoupledBlockPath_apply_coe {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (ω : Ω) (u : ↥(TimeSimplex T)) :
    decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω u =
      (decoupledBlockCompactPath hW1 hW2 hindep M ass Λ jN jQ jM ω u :
        L2Freq d →L[ℝ] L2Freq d) := by
  unfold decoupledBlockPath; exact compactPathToOpPath_apply _ u

lemma wickBlockPath_apply_coe {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (ω : Ω) (u : ↥(TimeSimplex T)) :
    wickBlockPath hW M ass Λ jN jQ jM ω u =
      (wickBlockCompactPath hW M ass Λ jN jQ jM ω u : L2Freq d →L[ℝ] L2Freq d) := by
  unfold wickBlockPath; exact compactPathToOpPath_apply _ u

lemma decoupledBlockPath_eq_compact {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (ω : Ω) :
    decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω =
      compactPathToOpPath (decoupledBlockCompactPath hW1 hW2 hindep M ass Λ jN jQ jM ω) := by
  unfold decoupledBlockPath; rfl

lemma wickBlockPath_eq_compact {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (ω : Ω) :
    wickBlockPath hW M ass Λ jN jQ jM ω =
      compactPathToOpPath (wickBlockCompactPath hW M ass Λ jN jQ jM ω) := by
  unfold wickBlockPath; rfl

lemma decoupledBlockCompactPath_ae_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ↥(TimeSimplex T)) :
    ∀ᵐ ω ∂P,
      decoupledBlockCompactPath hW1 hW2 hindep M ass Λ jN jQ jM ω u =
        stateDecoupledX hW1 hW2 hindep (stateOfModel M Λ jN jQ jM) u.1 ω :=
  canonDecoupledCompactPath_ae_eq hW1 hW2 hindep M ass jN jQ jM _ u.1 u.2

lemma wickBlockCompactPath_ae_eq {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ↥(TimeSimplex T)) :
    ∀ᵐ ω ∂P,
      wickBlockCompactPath hW M ass Λ jN jQ jM ω u =
        stateWickX hW (stateOfModel M Λ jN jQ jM) u.1 ω :=
  canonWickCompactPath_ae_eq hW M ass jN jQ jM _ u.1 u.2

lemma decoupledBlockCompactPath_eq_of_state_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    {Λ Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ}
    (hrho : (rhoGalerkin1 M.cs M.gm Λ jN, rhoGalerkin2 M.cs M.gm Λ jN) =
      (rhoGalerkin1 M.cs M.gm Λ₁ jN, rhoGalerkin2 M.cs M.gm Λ₁ jN))
    (htime : blockTimeTriple M Λ jN jQ jM = blockTimeTriple M Λ₂ jN jQ jM) :
    decoupledBlockCompactPath hW1 hW2 hindep M ass Λ jN jQ jM =
      canonDecoupledCompactPath hW1 hW2 hindep M ass jN jQ jM
        (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) := by
  have heq := stateOfModel_eq_pairStateOfModel_of_eq M hrho htime
  simp only [decoupledBlockCompactPath, heq]

lemma wickBlockCompactPath_eq_of_state_eq {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    {Λ Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ}
    (hrho : (rhoGalerkin1 M.cs M.gm Λ jN, rhoGalerkin2 M.cs M.gm Λ jN) =
      (rhoGalerkin1 M.cs M.gm Λ₁ jN, rhoGalerkin2 M.cs M.gm Λ₁ jN))
    (htime : blockTimeTriple M Λ jN jQ jM = blockTimeTriple M Λ₂ jN jQ jM) :
    wickBlockCompactPath hW M ass Λ jN jQ jM =
      canonWickCompactPath hW M ass jN jQ jM (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) := by
  have heq := stateOfModel_eq_pairStateOfModel_of_eq M hrho htime
  simp only [wickBlockCompactPath, heq]

end Papers.arxiv_2606_26065
