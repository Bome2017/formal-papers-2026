module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/


public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.TimeLiftSetup
public import Papers.arxiv_2606_26065.TimeLiftStateBounds

import Papers.arxiv_2606_26065.OrderZeroAmplitude
import Papers.arxiv_2606_26065.SchattenFlattenings
import Papers.arxiv_2606_26065.SymbolFlattening
import TauCeti.Analysis.OperatorIdeal.Family.Schatten

/-!
# Cutoff-Difference Base Flattening and Pullback Telescope

Constructs the cutoff-difference base flattening and proves the uniform and Hölder three-term
pullback telescope estimates `pullback_triple_bounds` used for fixed-block cutoff convergence
(`\eqref{eq:fixed-block-conv}`) in Theorem `thm:block`.

## Main declarations

* `Papers.arxiv_2606_26065.pullback_triple_bounds`: uniform and `θ`-Hölder cutoff-difference
  bounds for `statePullbackFlattening` along `jL → ∞`.

## Source correspondence

Supports `\eqref{eq:fixed-block-conv}` in Theorem `\label{thm:block}` (`zgq123456.tex:855-860`,
`908`) of `zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory Set TauCeti TauCeti.OperatorIdealFamily

namespace Papers.arxiv_2606_26065

/-! ### 1. Cutoff-Difference Base Flattening and Pullback Telescope -/

private def cutoffDiffAmp {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL : ℕ)
    (_ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (x : JointFreq d) : ℝ :=
  M.m (jL : GalerkinCutoff) jN jQ jM u x - M.m ⊤ jN jQ jM u x

private lemma cutoffDiffAmp_apply {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL : ℕ)
    (Λ' : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (x : JointFreq d) :
    cutoffDiffAmp M jL Λ' jN jQ jM u x =
      M.m (jL : GalerkinCutoff) jN jQ jM u x - M.m ⊤ jN jQ jM u x := by
  unfold cutoffDiffAmp; rfl

private lemma stateOfModel_r1 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (stateOfModel M Λ jN jQ jM).r1 = rhoGalerkin1 M.cs M.gm Λ jN := by
  rw [stateOfModel_eq_pairStateOfModel_self, pairStateOfModel_r1]

private lemma stateOfModel_r2 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (stateOfModel M Λ jN jQ jM).r2 = rhoGalerkin2 M.cs M.gm Λ jN := by
  rw [stateOfModel_eq_pairStateOfModel_self, pairStateOfModel_r2]

private lemma stateOfModel_mOn {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (stateOfModel M Λ jN jQ jM).mOn = fun u ↦ M.m Λ jN jQ jM u.1 := by
  rw [stateOfModel_eq_pairStateOfModel_self, pairStateOfModel_mOn]

private lemma stateOfModel_s1On {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (stateOfModel M Λ jN jQ jM).s1On = fun s ↦ M.S1 Λ jN s.1 := by
  rw [stateOfModel_eq_pairStateOfModel_self, pairStateOfModel_s1On]

private lemma stateOfModel_s2On {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (stateOfModel M Λ jN jQ jM).s2On = fun t ↦ M.S2 Λ jN t.1 := by
  rw [stateOfModel_eq_pairStateOfModel_self, pairStateOfModel_s2On]

private lemma baseKernel_state_eq_top {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {jL jN jQ jM : ℕ}
    (hge : M.cs.r1 * dyadicScale jN ≤ dyadicScale jL) (u : ↥(TimeSimplex T))
    (x : JointFreq d) :
    let stL := stateOfModel M (jL : GalerkinCutoff) jN jQ jM
    let stTop := stateOfModel M ⊤ jN jQ jM
    baseKernel M.kDet M.cs M.gm M.sk (stateAmp stL) (stateΛr stL) jN jQ jM u.1 x -
        baseKernel M.kDet M.cs M.gm M.sk (stateAmp stTop) (stateΛr stTop) jN jQ jM u.1 x =
      baseKernel M.kDet M.cs M.gm M.sk (cutoffDiffAmp M jL) ⊤ jN jQ jM u.1 x := by
  let stL := stateOfModel M (jL : GalerkinCutoff) jN jQ jM
  let stTop := stateOfModel M ⊤ jN jQ jM
  have hrho_top := rhoGalerkin_eq_top_of_ge M.cs M.gm hge
  have hspecL := stateΛr_spec stL
  have hspecT := stateΛr_spec stTop
  have hr1L : rhoGalerkin1 M.cs M.gm (stateΛr stL) jN = rhoGalerkin1 M.cs M.gm ⊤ jN := by
    rw [← hspecL.1]; dsimp only [stL]; rw [stateOfModel_r1]; exact hrho_top.1
  have hr2L : rhoGalerkin2 M.cs M.gm (stateΛr stL) jN = rhoGalerkin2 M.cs M.gm ⊤ jN := by
    rw [← hspecL.2]; dsimp only [stL]; rw [stateOfModel_r2]; exact hrho_top.2
  have hr1T : rhoGalerkin1 M.cs M.gm (stateΛr stTop) jN = rhoGalerkin1 M.cs M.gm ⊤ jN := by
    rw [← hspecT.1]; dsimp only [stTop]; rw [stateOfModel_r1]
  have hr2T : rhoGalerkin2 M.cs M.gm (stateΛr stTop) jN = rhoGalerkin2 M.cs M.gm ⊤ jN := by
    rw [← hspecT.2]; dsimp only [stTop]; rw [stateOfModel_r2]
  have hmL : stL.mOn u x = M.m (jL : GalerkinCutoff) jN jQ jM u.1 x := by
    dsimp only [stL]; rw [stateOfModel_mOn]
  have hmT : stTop.mOn u x = M.m ⊤ jN jQ jM u.1 x := by
    dsimp only [stTop]; rw [stateOfModel_mOn]
  dsimp only [stL, stTop] at hr1L hr2L hr1T hr2T hmL hmT ⊢
  rw [baseKernel_apply, baseKernel_apply, baseKernel_apply, stateAmp_eq, stateAmp_eq,
    hr1L, hr2L, hr1T, hr2T, hmL, hmT, cutoffDiffAmp_apply]
  ring

private lemma diffAmp_contDiff {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (u : ↥(TimeSimplex T)) (Λ₀ : GalerkinCutoff) :
    ContDiff ℝ K (cutoffDiffAmp M jL Λ₀ jN jQ jM u.1) := by
  have heq : cutoffDiffAmp M jL Λ₀ jN jQ jM u.1 =
      M.m (jL : GalerkinCutoff) jN jQ jM u.1 - M.m ⊤ jN jQ jM u.1 := rfl
  rw [heq]
  exact (M.hm_smooth (jL : GalerkinCutoff) jN jQ jM u.1 u.2).sub
    (M.hm_smooth ⊤ jN jQ jM u.1 u.2)

private lemma diffAmp_bddAbove {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (u : ↥(TimeSimplex T)) (Λ₀ : GalerkinCutoff) :
    ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦
      ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM
        (cutoffDiffAmp M jL Λ₀ jN jQ jM u.1)) y‖) :=
  bddAbove_rescaledAmplitude_sub jN jQ jM
    (M.hm_smooth (jL : GalerkinCutoff) jN jQ jM u.1 u.2) (M.hm_smooth ⊤ jN jQ jM u.1 u.2)
    (M.hm_bdd (jL : GalerkinCutoff) jN jQ jM u.1 u.2) (M.hm_bdd ⊤ jN jQ jM u.1 u.2)

private lemma diffKernel_memLp {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (u : ↥(TimeSimplex T)) :
    MemLp (baseKernel M.kDet M.cs M.gm M.sk (cutoffDiffAmp M jL) ⊤ jN jQ jM u.1) 2 volume :=
  memLp_baseKernel M.kDet M.cs M.gm M.sk (cutoffDiffAmp M jL) ⊤ jN jQ jM u.1
    (diffAmp_contDiff M jL jN jQ jM u ⊤)
    (diffAmp_bddAbove M jL jN jQ jM u ⊤)

private def diffBaseForm {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (u : ↥(TimeSimplex T)) :
    FourLinearForm (L2Freq d) (L2Freq d) (L2Freq d) (L2Freq d) :=
  fourLinearFormOfL2Kernel
    (baseKernel M.kDet M.cs M.gm M.sk (cutoffDiffAmp M jL) ⊤ jN jQ jM u.1)
    (diffKernel_memLp M jL jN jQ jM u)

private lemma diffBaseForm_def {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (u : ↥(TimeSimplex T)) :
    diffBaseForm M jL jN jQ jM u = fourLinearFormOfL2Kernel
      (baseKernel M.kDet M.cs M.gm M.sk (cutoffDiffAmp M jL) ⊤ jN jQ jM u.1)
      (diffKernel_memLp M jL jN jQ jM u) := by
  unfold diffBaseForm; rfl

private def diffBaseFlattening {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (u : ↥(TimeSimplex T)) :
    FourFlatteningSystem (diffBaseForm M jL jN jQ jM u) :=
  fourFlatteningSystemOfL2Kernel
    (baseKernel M.kDet M.cs M.gm M.sk (cutoffDiffAmp M jL) ⊤ jN jQ jM u.1)
    (diffKernel_memLp M jL jN jQ jM u)

private lemma sk_const_nonneg {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) : 0 ≤ M.sk.const := by
  rw [SoftIncidenceKernel.const_def]
  exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)

private lemma dyadicFlatScale_nonneg (d : ℕ) (r : ℝ) (jN jQ jM : ℕ) :
    0 ≤ dyadicFlatScale d r jN jQ jM := by
  rw [dyadicFlatScale_apply]
  have := (dyadicScale_pos jN).le; have := (dyadicScale_pos jQ).le
  have := (dyadicScale_pos jM).le; positivity

private def diffCflat {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) : ℝ :=
  max (schatten_baseFourFlattening_le M.hK M.cs).choose
    (schatten_baseFourFlattening_diff_le M.hK M.cs).choose

private lemma diffCflat_nonneg {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) : 0 ≤ diffCflat M :=
  le_max_of_le_left (schatten_baseFourFlattening_le M.hK M.cs).choose_spec.1

private lemma diffFlattening_schatten {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (u : ↥(TimeSimplex T)) {r : ℝ} (hr : 2 ≤ r) :
    HasFourFlatteningSchatten r (diffBaseFlattening M jL jN jQ jM u) ∧
      maxFlatteningSchattenNorm r (one_le_two.trans hr)
          (diffBaseFlattening M jL jN jQ jM u) ≤
        diffCflat M * M.kDet jN * M.sk.const *
          symbolNorm K jN jQ jM (fun x ↦
            M.m (jL : GalerkinCutoff) jN jQ jM u.1 x - M.m ⊤ jN jQ jM u.1 x) *
          dyadicFlatScale d r jN jQ jM := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have h_base := diffKernel_memLp M jL jN jQ jM u
  have hm := (schatten_baseFourFlattening_le M.hK M.cs).choose_spec.2 (r := r) hr M.kDet M.gm
    M.sk (cutoffDiffAmp M jL) ⊤ jN jQ jM u.1 (diffAmp_contDiff M jL jN jQ jM u ⊤)
    (diffAmp_bddAbove M jL jN jQ jM u ⊤)
  have h1 : (schatten ℝ r hr1).gauge (diffBaseFlattening M jL jN jQ jM u).f1 ≠ ∞ := hm.1
  have h2 : (schatten ℝ r hr1).gauge (diffBaseFlattening M jL jN jQ jM u).f2 ≠ ∞ := hm.2.1
  have h3 : (schatten ℝ r hr1).gauge (diffBaseFlattening M jL jN jQ jM u).f3 ≠ ∞ := hm.2.2.1
  have h4 : (schatten ℝ r hr1).gauge (diffBaseFlattening M jL jN jQ jM u).f4 ≠ ∞ := hm.2.2.2.1
  have h5 := hm.2.2.2.2
  have hk_abs : |M.kDet jN| = M.kDet jN := abs_of_pos (M.hkDet_pos jN)
  have hsk_nn := sk_const_nonneg M
  have hk_nn : 0 ≤ M.kDet jN := (M.hkDet_pos jN).le
  have hflat_nn := dyadicFlatScale_nonneg d r jN jQ jM
  have hsym_nn : 0 ≤ symbolNorm K jN jQ jM (cutoffDiffAmp M jL ⊤ jN jQ jM u.1) :=
    (abs_nonneg _).trans
      (abs_amplitude_le_symbolNorm jN jQ jM (diffAmp_bddAbove M jL jN jQ jM u ⊤) 0)
  have hC1_le : (schatten_baseFourFlattening_le M.hK M.cs).choose ≤ diffCflat M := le_max_left _ _
  have hmax_eq := maxFlatteningSchattenNorm_eq_of_eq hr1 (diffBaseForm_def M jL jN jQ jM u)
    (diffBaseFlattening M jL jN jQ jM u) (fourFlatteningSystemOfL2Kernel _ h_base)
  refine ⟨?_, ?_⟩
  · rw [hasFourFlatteningSchatten_iff]
    refine ⟨hr1, ?_, ?_, ?_, ?_⟩
    · exact OperatorGauge.mem_finiteSubmodule.2
        (by rw [operatorGauge_apply]; exact lt_top_iff_ne_top.2 h1)
    · exact OperatorGauge.mem_finiteSubmodule.2
        (by rw [operatorGauge_apply]; exact lt_top_iff_ne_top.2 h2)
    · exact OperatorGauge.mem_finiteSubmodule.2
        (by rw [operatorGauge_apply]; exact lt_top_iff_ne_top.2 h3)
    · exact OperatorGauge.mem_finiteSubmodule.2
        (by rw [operatorGauge_apply]; exact lt_top_iff_ne_top.2 h4)
  · rw [hk_abs] at h5
    have hcd : cutoffDiffAmp M jL ⊤ jN jQ jM u.1 =
        fun x ↦ M.m (jL : GalerkinCutoff) jN jQ jM u.1 x - M.m ⊤ jN jQ jM u.1 x := rfl
    rw [hcd] at hsym_nn
    rw [hmax_eq, ← hcd]
    exact h5.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le hk_nn) hsk_nn)
        hsym_nn)
      hflat_nn)

private lemma diffFlattening_sub_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (u v : ↥(TimeSimplex T)) {r : ℝ} (hr : 2 ≤ r) :
    maxFlatteningSchattenNorm r (one_le_two.trans hr)
        (subFourFlattening (diffBaseFlattening M jL jN jQ jM u)
          (diffBaseFlattening M jL jN jQ jM v)) ≤
      diffCflat M * M.kDet jN * M.sk.const *
        symbolNorm K jN jQ jM (fun x ↦
          (M.m (jL : GalerkinCutoff) jN jQ jM u.1 x - M.m ⊤ jN jQ jM u.1 x) -
          (M.m (jL : GalerkinCutoff) jN jQ jM v.1 x - M.m ⊤ jN jQ jM v.1 x)) *
        dyadicFlatScale d r jN jQ jM := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hmu := diffAmp_contDiff M jL jN jQ jM u ⊤
  have hmv := diffAmp_contDiff M jL jN jQ jM v ⊤
  have hbu := diffAmp_bddAbove M jL jN jQ jM u ⊤
  have hbv := diffAmp_bddAbove M jL jN jQ jM v ⊤
  have hfd := ((schatten_baseFourFlattening_diff_le M.hK M.cs).choose_spec.2
    (r := r) hr M.kDet M.gm M.sk (cutoffDiffAmp M jL) ⊤ jN jQ jM u.1 v.1
    hmu hmv hbu hbv).2.2.2.2
  have hform_eq : diffBaseForm M jL jN jQ jM u - diffBaseForm M jL jN jQ jM v =
      fourLinearFormOfL2Kernel _
        ((diffKernel_memLp M jL jN jQ jM u).sub (diffKernel_memLp M jL jN jQ jM v)) :=
    (congrArg₂ (· - ·) (diffBaseForm_def M jL jN jQ jM u)
      (diffBaseForm_def M jL jN jQ jM v)).trans (fourLinearFormOfL2Kernel_sub _ _).symm
  have hmax_eq := maxFlatteningSchattenNorm_eq_of_eq hr1 hform_eq
    (subFourFlattening (diffBaseFlattening M jL jN jQ jM u)
      (diffBaseFlattening M jL jN jQ jM v))
    (fourFlatteningSystemOfL2Kernel _
      ((diffKernel_memLp M jL jN jQ jM u).sub (diffKernel_memLp M jL jN jQ jM v)))
  have hk_abs : |M.kDet jN| = M.kDet jN := abs_of_pos (M.hkDet_pos jN)
  have hsk_nn := sk_const_nonneg M
  have hk_nn : 0 ≤ M.kDet jN := (M.hkDet_pos jN).le
  have hflat_nn := dyadicFlatScale_nonneg d r jN jQ jM
  have hsym_nn : 0 ≤ symbolNorm K jN jQ jM (fun x ↦
      cutoffDiffAmp M jL ⊤ jN jQ jM u.1 x - cutoffDiffAmp M jL ⊤ jN jQ jM v.1 x) :=
    (abs_nonneg _).trans (abs_amplitude_le_symbolNorm jN jQ jM
      (bddAbove_rescaledAmplitude_sub jN jQ jM hmu hmv hbu hbv) 0)
  have hC2_le : (schatten_baseFourFlattening_diff_le M.hK M.cs).choose ≤ diffCflat M :=
    le_max_right _ _
  have hrhs : (schatten_baseFourFlattening_diff_le M.hK M.cs).choose * |M.kDet jN| * M.sk.const *
        symbolNorm K jN jQ jM (fun x ↦
          cutoffDiffAmp M jL ⊤ jN jQ jM u.1 x - cutoffDiffAmp M jL ⊤ jN jQ jM v.1 x) *
        dyadicFlatScale d r jN jQ jM ≤
      diffCflat M * M.kDet jN * M.sk.const *
        symbolNorm K jN jQ jM (fun x ↦
          (M.m (jL : GalerkinCutoff) jN jQ jM u.1 x - M.m ⊤ jN jQ jM u.1 x) -
          (M.m (jL : GalerkinCutoff) jN jQ jM v.1 x - M.m ⊤ jN jQ jM v.1 x)) *
        dyadicFlatScale d r jN jQ jM := by
    rw [hk_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_le hk_nn) hsk_nn) hsym_nn)
      hflat_nn
  exact hmax_eq.trans_le (hfd.trans hrhs)

private lemma topStateBase_flat_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jN jQ jM : ℕ)
    (u : ↥(TimeSimplex T)) {r : ℝ} (hr : 2 ≤ r) :
    maxFlatteningSchattenNorm r (one_le_two.trans hr)
        (stateBaseFlattening (stateOfModel M ⊤ jN jQ jM) u) ≤
      diffCflat M * M.kDet jN * M.sk.const * M.C_m * dyadicFlatScale d r jN jQ jM := by
  let st := stateOfModel M ⊤ jN jQ jM
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hmu : ContDiff ℝ K (stateAmp st (stateΛr st) jN jQ jM u.1) := by
    rw [stateAmp_eq]; exact st.hm_smooth u
  have hbu : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k
      (rescaledAmplitude jN jQ jM (stateAmp st (stateΛr st) jN jQ jM u.1)) y‖) := by
    rw [stateAmp_eq]; exact st.hm_bdd u
  have h_base := memLp_baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st)
    jN jQ jM u.1 hmu hbu
  have hm := ((schatten_baseFourFlattening_le M.hK M.cs).choose_spec.2
    (r := r) hr M.kDet M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1 hmu hbu).2.2.2.2
  have hsym : symbolNorm K jN jQ jM (stateAmp st (stateΛr st) jN jQ jM u.1) ≤ M.C_m := by
    rw [stateAmp_eq]; exact st.hm_size u
  have hsym_nn : 0 ≤ symbolNorm K jN jQ jM (stateAmp st (stateΛr st) jN jQ jM u.1) :=
    (abs_nonneg _).trans (abs_amplitude_le_symbolNorm jN jQ jM hbu 0)
  have hform_eq : stateBaseForm st u = fourLinearFormOfL2Kernel
      (baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1) h_base :=
    stateBaseForm_def st u
  have hmax_eq := maxFlatteningSchattenNorm_eq_of_eq hr1 hform_eq
    (stateBaseFlattening st u) (fourFlatteningSystemOfL2Kernel _ h_base)
  have hk_abs : |M.kDet jN| = M.kDet jN := abs_of_pos (M.hkDet_pos jN)
  have hsk_nn := sk_const_nonneg M
  have hk_nn : 0 ≤ M.kDet jN := (M.hkDet_pos jN).le
  have hflat_nn := dyadicFlatScale_nonneg d r jN jQ jM
  have hC1_le : (schatten_baseFourFlattening_le M.hK M.cs).choose ≤ diffCflat M := le_max_left _ _
  rw [hk_abs] at hm
  rw [hmax_eq]
  exact hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le hk_nn) hsk_nn)
      hsym hsym_nn (mul_nonneg (mul_nonneg (diffCflat_nonneg M) hk_nn) hsk_nn))
    hflat_nn)

private lemma topStateBase_sub_flat_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (u v : ↥(TimeSimplex T)) {θ r : ℝ} (hθ_pos : 0 < θ)
    (hθ_le : θ ≤ ass.theta0) (hr : 2 ≤ r) :
    maxFlatteningSchattenNorm r (one_le_two.trans hr)
        (subFourFlattening
          (stateBaseFlattening (stateOfModel M ⊤ jN jQ jM) u)
          (stateBaseFlattening (stateOfModel M ⊤ jN jQ jM) v)) ≤
      diffCflat M * M.kDet jN * M.sk.const *
        (ass.C_theta θ * (ass.Theta0 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) *
        dyadicFlatScale d r jN jQ jM := by
  let st := stateOfModel M ⊤ jN jQ jM
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hmu : ContDiff ℝ K (stateAmp st (stateΛr st) jN jQ jM u.1) := by
    rw [stateAmp_eq]; exact st.hm_smooth u
  have hmv : ContDiff ℝ K (stateAmp st (stateΛr st) jN jQ jM v.1) := by
    rw [stateAmp_eq]; exact st.hm_smooth v
  have hbu : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k
      (rescaledAmplitude jN jQ jM (stateAmp st (stateΛr st) jN jQ jM u.1)) y‖) := by
    rw [stateAmp_eq]; exact st.hm_bdd u
  have hbv : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k
      (rescaledAmplitude jN jQ jM (stateAmp st (stateΛr st) jN jQ jM v.1)) y‖) := by
    rw [stateAmp_eq]; exact st.hm_bdd v
  have hfd := ((schatten_baseFourFlattening_diff_le M.hK M.cs).choose_spec.2
    (r := r) hr M.kDet M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1 v.1
    hmu hmv hbu hbv).2.2.2.2
  have hform_eq : stateBaseForm st u - stateBaseForm st v =
      fourLinearFormOfL2Kernel _ ((stateMemLp st u).sub (stateMemLp st v)) :=
    (congrArg₂ (· - ·) (stateBaseForm_def st u) (stateBaseForm_def st v)).trans
      (fourLinearFormOfL2Kernel_sub _ _).symm
  have hmax_eq := maxFlatteningSchattenNorm_eq_of_eq hr1 hform_eq
    (subFourFlattening (stateBaseFlattening st u) (stateBaseFlattening st v))
    (fourFlatteningSystemOfL2Kernel _ ((stateMemLp st u).sub (stateMemLp st v)))
  have hminc : symbolNorm K jN jQ jM (fun x ↦ stateAmp st (stateΛr st) jN jQ jM u.1 x -
      stateAmp st (stateΛr st) jN jQ jM v.1 x) ≤
      ass.C_theta θ * (ass.Theta0 jN) ^ θ * (simplexDist u.1 v.1) ^ θ := by
    have h1 := ass.m_inc hθ_pos hθ_le ⊤ jN jQ jM u.1 u.2 v.1 v.2
    have h2' : (fun x ↦ stateAmp st (stateΛr st) jN jQ jM u.1 x -
        stateAmp st (stateΛr st) jN jQ jM v.1 x) =
        fun x ↦ M.m ⊤ jN jQ jM u.1 x - M.m ⊤ jN jQ jM v.1 x := by
      ext x; rw [stateAmp_eq, stateAmp_eq]; dsimp only [st]; rw [stateOfModel_mOn]
    rwa [h2']
  have hsym_nn : 0 ≤ symbolNorm K jN jQ jM (fun x ↦
      stateAmp st (stateΛr st) jN jQ jM u.1 x - stateAmp st (stateΛr st) jN jQ jM v.1 x) :=
    (abs_nonneg _).trans (abs_amplitude_le_symbolNorm jN jQ jM
      (bddAbove_rescaledAmplitude_sub jN jQ jM hmu hmv hbu hbv) 0)
  have hk_abs : |M.kDet jN| = M.kDet jN := abs_of_pos (M.hkDet_pos jN)
  have hsk_nn := sk_const_nonneg M
  have hk_nn : 0 ≤ M.kDet jN := (M.hkDet_pos jN).le
  have hflat_nn := dyadicFlatScale_nonneg d r jN jQ jM
  have hC2_le : (schatten_baseFourFlattening_diff_le M.hK M.cs).choose ≤ diffCflat M :=
    le_max_right _ _
  have hrhs : (schatten_baseFourFlattening_diff_le M.hK M.cs).choose * |M.kDet jN| * M.sk.const *
        symbolNorm K jN jQ jM (fun x ↦
          stateAmp st (stateΛr st) jN jQ jM u.1 x -
          stateAmp st (stateΛr st) jN jQ jM v.1 x) *
        dyadicFlatScale d r jN jQ jM ≤
      diffCflat M * M.kDet jN * M.sk.const *
        (ass.C_theta θ * (ass.Theta0 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) *
        dyadicFlatScale d r jN jQ jM := by
    rw [hk_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_le hk_nn) hsk_nn)
        hminc hsym_nn (mul_nonneg (mul_nonneg (diffCflat_nonneg M) hk_nn) hsk_nn))
      hflat_nn
  exact hmax_eq.trans_le (hfd.trans hrhs)

private def diffPullbackQ1 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ) (u : ↥(TimeSimplex T)) :
    FourFlatteningSystem (pullbackLeft (diffBaseForm M jL jN jQ jM u)
      (stateS1Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u)
      (stateS2Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u)) :=
  pullbackFourFlattening (diffBaseFlattening M jL jN jQ jM u)
    (stateS1Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u)
    (stateS2Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u)

private def diffPullbackQ2 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ) (u : ↥(TimeSimplex T)) :
    FourFlatteningSystem (pullbackLeft (stateBaseForm (stateOfModel M ⊤ jN jQ jM) u)
      (stateS1Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u -
        stateS1Adj (stateOfModel M ⊤ jN jQ jM) u)
      (stateS2Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u)) :=
  pullbackFourFlattening (stateBaseFlattening (stateOfModel M ⊤ jN jQ jM) u)
    (stateS1Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u -
      stateS1Adj (stateOfModel M ⊤ jN jQ jM) u)
    (stateS2Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u)

private def diffPullbackQ3 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ) (u : ↥(TimeSimplex T)) :
    FourFlatteningSystem (pullbackLeft (stateBaseForm (stateOfModel M ⊤ jN jQ jM) u)
      (stateS1Adj (stateOfModel M ⊤ jN jQ jM) u)
      (stateS2Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u -
        stateS2Adj (stateOfModel M ⊤ jN jQ jM) u)) :=
  pullbackFourFlattening (stateBaseFlattening (stateOfModel M ⊤ jN jQ jM) u)
    (stateS1Adj (stateOfModel M ⊤ jN jQ jM) u)
    (stateS2Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u -
      stateS2Adj (stateOfModel M ⊤ jN jQ jM) u)

private lemma diffBaseFlattening_sub_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {jL jN jQ jM : ℕ}
    (hge : M.cs.r1 * dyadicScale jN ≤ dyadicScale jL) (u : ↥(TimeSimplex T)) :
    let stL := stateOfModel M (jL : GalerkinCutoff) jN jQ jM
    let stTop := stateOfModel M ⊤ jN jQ jM
    (subFourFlattening (stateBaseFlattening stL u) (stateBaseFlattening stTop u)).f1 =
        (diffBaseFlattening M jL jN jQ jM u).f1 ∧
      (subFourFlattening (stateBaseFlattening stL u) (stateBaseFlattening stTop u)).f2 =
        (diffBaseFlattening M jL jN jQ jM u).f2 ∧
      (subFourFlattening (stateBaseFlattening stL u) (stateBaseFlattening stTop u)).f3 =
        (diffBaseFlattening M jL jN jQ jM u).f3 ∧
      (subFourFlattening (stateBaseFlattening stL u) (stateBaseFlattening stTop u)).f4 =
        (diffBaseFlattening M jL jN jQ jM u).f4 := by
  let stL := stateOfModel M (jL : GalerkinCutoff) jN jQ jM
  let stTop := stateOfModel M ⊤ jN jQ jM
  have hker : (fun x ↦ baseKernel M.kDet M.cs M.gm M.sk (stateAmp stL) (stateΛr stL)
        jN jQ jM u.1 x -
      baseKernel M.kDet M.cs M.gm M.sk (stateAmp stTop) (stateΛr stTop) jN jQ jM u.1 x) =
      baseKernel M.kDet M.cs M.gm M.sk (cutoffDiffAmp M jL) ⊤ jN jQ jM u.1 :=
    funext fun x ↦ baseKernel_state_eq_top M hge u x
  have hcongr : ∀ {K₁ K₂ : JointFreq d → ℝ} (h₁ : MemLp K₁ 2 volume) (h₂ : MemLp K₂ 2 volume),
      K₁ = K₂ → fourLinearFormOfL2Kernel K₁ h₁ = fourLinearFormOfL2Kernel K₂ h₂ := by
    rintro K₁ K₂ h₁ h₂ rfl; rfl
  have hform : stateBaseForm stL u - stateBaseForm stTop u = diffBaseForm M jL jN jQ jM u := by
    rw [stateBaseForm_def, stateBaseForm_def, ← fourLinearFormOfL2Kernel_sub]
    dsimp only [diffBaseForm]
    exact hcongr _ _ hker
  exact fourFlatteningSystem_eq_of_eq hform _ _

private lemma pullback_triple_decomp_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (hge : M.cs.r1 * dyadicScale jN ≤ dyadicScale jL) (u : ↥(TimeSimplex T)) :
    let Fdiff := subFourFlattening
      (statePullbackFlattening (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u)
      (statePullbackFlattening (stateOfModel M ⊤ jN jQ jM) u)
    Fdiff.f1 = (diffPullbackQ1 M jL jN jQ jM u).f1 + (diffPullbackQ2 M jL jN jQ jM u).f1 +
        (diffPullbackQ3 M jL jN jQ jM u).f1 ∧
      Fdiff.f2 = (diffPullbackQ1 M jL jN jQ jM u).f2 + (diffPullbackQ2 M jL jN jQ jM u).f2 +
        (diffPullbackQ3 M jL jN jQ jM u).f2 ∧
      Fdiff.f3 = (diffPullbackQ1 M jL jN jQ jM u).f3 + (diffPullbackQ2 M jL jN jQ jM u).f3 +
        (diffPullbackQ3 M jL jN jQ jM u).f3 ∧
      Fdiff.f4 = (diffPullbackQ1 M jL jN jQ jM u).f4 + (diffPullbackQ2 M jL jN jQ jM u).f4 +
        (diffPullbackQ3 M jL jN jQ jM u).f4 := by
  let stL := stateOfModel M (jL : GalerkinCutoff) jN jQ jM
  let stT := stateOfModel M ⊤ jN jQ jM
  have hpbL := statePullbackFlattening_def stL u
  have hpbT := statePullbackFlattening_def stT u
  have h3 := sub_pullbackFourFlattening_eq (stateBaseFlattening stL u) (stateBaseFlattening stT u)
    (stateS1Adj stL u) (stateS1Adj stT u) (stateS2Adj stL u) (stateS2Adj stT u)
  have hbase := diffBaseFlattening_sub_eq M (jQ := jQ) (jM := jM) hge u
  have hq1_1 : (pullbackFourFlattening (subFourFlattening (stateBaseFlattening stL u)
      (stateBaseFlattening stT u)) (stateS1Adj stL u) (stateS2Adj stL u)).f1 =
      (diffPullbackQ1 M jL jN jQ jM u).f1 := by
    dsimp only [diffPullbackQ1]
    exact (pullbackFourFlattening_f1 _ _ _).trans
      ((congrArg (fun X ↦ X ∘L hilbertTensorMap (hilbertTensorMap (stateS1Adj stL u)
        (stateS2Adj stL u)) (ContinuousLinearMap.id ℝ (L2Freq d))) hbase.1).trans
        (pullbackFourFlattening_f1 (diffBaseFlattening M jL jN jQ jM u)
          (stateS1Adj stL u) (stateS2Adj stL u)).symm)
  have hq1_2 : (pullbackFourFlattening (subFourFlattening (stateBaseFlattening stL u)
      (stateBaseFlattening stT u)) (stateS1Adj stL u) (stateS2Adj stL u)).f2 =
      (diffPullbackQ1 M jL jN jQ jM u).f2 := by
    dsimp only [diffPullbackQ1]
    exact (pullbackFourFlattening_f2 _ _ _).trans
      ((congrArg (fun X ↦ X ∘L hilbertTensorMap (hilbertTensorMap (stateS1Adj stL u)
        (stateS2Adj stL u)) (ContinuousLinearMap.id ℝ (L2Freq d))) hbase.2.1).trans
        (pullbackFourFlattening_f2 (diffBaseFlattening M jL jN jQ jM u)
          (stateS1Adj stL u) (stateS2Adj stL u)).symm)
  have hq1_3 : (pullbackFourFlattening (subFourFlattening (stateBaseFlattening stL u)
      (stateBaseFlattening stT u)) (stateS1Adj stL u) (stateS2Adj stL u)).f3 =
      (diffPullbackQ1 M jL jN jQ jM u).f3 := by
    dsimp only [diffPullbackQ1]
    exact (pullbackFourFlattening_f3 _ _ _).trans
      ((congrArg (fun X ↦ hilbertTensorMap (ContinuousLinearMap.adjoint (stateS2Adj stL u))
        (ContinuousLinearMap.id ℝ (L2Freq d)) ∘L X ∘L
          hilbertTensorMap (stateS1Adj stL u) (ContinuousLinearMap.id ℝ (L2Freq d)))
        hbase.2.2.1).trans
        (pullbackFourFlattening_f3 (diffBaseFlattening M jL jN jQ jM u)
          (stateS1Adj stL u) (stateS2Adj stL u)).symm)
  have hq1_4 : (pullbackFourFlattening (subFourFlattening (stateBaseFlattening stL u)
      (stateBaseFlattening stT u)) (stateS1Adj stL u) (stateS2Adj stL u)).f4 =
      (diffPullbackQ1 M jL jN jQ jM u).f4 := by
    dsimp only [diffPullbackQ1]
    exact (pullbackFourFlattening_f4 _ _ _).trans
      ((congrArg (fun X ↦ hilbertTensorMap (ContinuousLinearMap.adjoint (stateS1Adj stL u))
        (ContinuousLinearMap.id ℝ (L2Freq d)) ∘L X ∘L
          hilbertTensorMap (stateS2Adj stL u) (ContinuousLinearMap.id ℝ (L2Freq d)))
        hbase.2.2.2).trans
        (pullbackFourFlattening_f4 (diffBaseFlattening M jL jN jQ jM u)
          (stateS1Adj stL u) (stateS2Adj stL u)).symm)
  exact
    ⟨((subFourFlattening_f1 _ _).trans (congrArg₂ (· - ·) hpbL.1 hpbT.1)).trans
        (h3.1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hq1_1 rfl) rfl)),
     ((subFourFlattening_f2 _ _).trans (congrArg₂ (· - ·) hpbL.2.1 hpbT.2.1)).trans
        (h3.2.1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hq1_2 rfl) rfl)),
     ((subFourFlattening_f3 _ _).trans (congrArg₂ (· - ·) hpbL.2.2.1 hpbT.2.2.1)).trans
        (h3.2.2.1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hq1_3 rfl) rfl)),
     ((subFourFlattening_f4 _ _).trans (congrArg₂ (· - ·) hpbL.2.2.2 hpbT.2.2.2)).trans
        (h3.2.2.2.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hq1_4 rfl) rfl))⟩

private lemma isSchatten_diffPullbackQ {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ) (u : ↥(TimeSimplex T))
    {r : ℝ} (hr : 2 ≤ r) :
    HasFourFlatteningSchatten r (diffPullbackQ1 M jL jN jQ jM u) ∧
      HasFourFlatteningSchatten r (diffPullbackQ2 M jL jN jQ jM u) ∧
      HasFourFlatteningSchatten r (diffPullbackQ3 M jL jN jQ jM u) := by
  have hd := hasFourFlatteningSchatten_iff.mp (diffFlattening_schatten M jL jN jQ jM u hr).1
  have ht := hasFourFlatteningSchatten_iff.mp
    (stateBaseFlattening_schatten (stateOfModel M ⊤ jN jQ jM) u hr)
  refine ⟨hasFourFlatteningSchatten_iff.mpr ⟨one_le_two.trans hr, ?_⟩,
    hasFourFlatteningSchatten_iff.mpr ⟨one_le_two.trans hr, ?_⟩,
    hasFourFlatteningSchatten_iff.mpr ⟨one_le_two.trans hr, ?_⟩⟩
  · exact isSchatten_pullbackFourFlattening hd.2 _ _
  · exact isSchatten_pullbackFourFlattening ht.2 _ _
  · exact isSchatten_pullbackFourFlattening ht.2 _ _

private lemma gaugeSubSum_add3_le {𝒜 ℬ 𝒞 ℰ : Type*}
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
    [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
    [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
    {r : ℝ} (hr1 : 1 ≤ r)
    {Ha Hb Ha1 Ha2 Ha3 Hb1 Hb2 Hb3 : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    {Fa : FourFlatteningSystem Ha} {Fb : FourFlatteningSystem Hb}
    {Qa1 : FourFlatteningSystem Ha1} {Qa2 : FourFlatteningSystem Ha2}
    {Qa3 : FourFlatteningSystem Ha3} {Qb1 : FourFlatteningSystem Hb1}
    {Qb2 : FourFlatteningSystem Hb2} {Qb3 : FourFlatteningSystem Hb3}
    (hFa : Fa.f1 = Qa1.f1 + Qa2.f1 + Qa3.f1 ∧ Fa.f2 = Qa1.f2 + Qa2.f2 + Qa3.f2 ∧
      Fa.f3 = Qa1.f3 + Qa2.f3 + Qa3.f3 ∧ Fa.f4 = Qa1.f4 + Qa2.f4 + Qa3.f4)
    (hFb : Fb.f1 = Qb1.f1 + Qb2.f1 + Qb3.f1 ∧ Fb.f2 = Qb1.f2 + Qb2.f2 + Qb3.f2 ∧
      Fb.f3 = Qb1.f3 + Qb2.f3 + Qb3.f3 ∧ Fb.f4 = Qb1.f4 + Qb2.f4 + Qb3.f4)
    (hQa1 : HasFourFlatteningSchatten r Qa1) (hQa2 : HasFourFlatteningSchatten r Qa2)
    (hQa3 : HasFourFlatteningSchatten r Qa3) (hQb1 : HasFourFlatteningSchatten r Qb1)
    (hQb2 : HasFourFlatteningSchatten r Qb2) (hQb3 : HasFourFlatteningSchatten r Qb3) :
    gaugeSubSum hr1 Fa Fb ≤
      gaugeSubSum hr1 Qa1 Qb1 + gaugeSubSum hr1 Qa2 Qb2 + gaugeSubSum hr1 Qa3 Qb3 := by
  have sa1 := hasFourFlatteningSchatten_iff.mp hQa1
  have sa2 := hasFourFlatteningSchatten_iff.mp hQa2
  have sa3 := hasFourFlatteningSchatten_iff.mp hQa3
  have sb1 := hasFourFlatteningSchatten_iff.mp hQb1
  have sb2 := hasFourFlatteningSchatten_iff.mp hQb2
  have sb3 := hasFourFlatteningSchatten_iff.mp hQb3
  have hb1 : ((schatten ℝ r hr1).gauge (Fa.f1 - Fb.f1)).toReal ≤
      ((schatten ℝ r hr1).gauge (Qa1.f1 - Qb1.f1)).toReal +
      ((schatten ℝ r hr1).gauge (Qa2.f1 - Qb2.f1)).toReal +
      ((schatten ℝ r hr1).gauge (Qa3.f1 - Qb3.f1)).toReal := by
    rw [hFa.1, hFb.1, show (Qa1.f1 + Qa2.f1 + Qa3.f1) - (Qb1.f1 + Qb2.f1 + Qb3.f1) =
        (Qa1.f1 - Qb1.f1) + (Qa2.f1 - Qb2.f1) + (Qa3.f1 - Qb3.f1) by abel]
    exact gauge_add3_toReal_le hr1 (Submodule.sub_mem _ sa1.2.1 sb1.2.1)
      (Submodule.sub_mem _ sa2.2.1 sb2.2.1) (Submodule.sub_mem _ sa3.2.1 sb3.2.1)
  have hb2 : ((schatten ℝ r hr1).gauge (Fa.f2 - Fb.f2)).toReal ≤
      ((schatten ℝ r hr1).gauge (Qa1.f2 - Qb1.f2)).toReal +
      ((schatten ℝ r hr1).gauge (Qa2.f2 - Qb2.f2)).toReal +
      ((schatten ℝ r hr1).gauge (Qa3.f2 - Qb3.f2)).toReal := by
    rw [hFa.2.1, hFb.2.1, show (Qa1.f2 + Qa2.f2 + Qa3.f2) - (Qb1.f2 + Qb2.f2 + Qb3.f2) =
        (Qa1.f2 - Qb1.f2) + (Qa2.f2 - Qb2.f2) + (Qa3.f2 - Qb3.f2) by abel]
    exact gauge_add3_toReal_le hr1 (Submodule.sub_mem _ sa1.2.2.1 sb1.2.2.1)
      (Submodule.sub_mem _ sa2.2.2.1 sb2.2.2.1) (Submodule.sub_mem _ sa3.2.2.1 sb3.2.2.1)
  have hb3 : ((schatten ℝ r hr1).gauge (Fa.f3 - Fb.f3)).toReal ≤
      ((schatten ℝ r hr1).gauge (Qa1.f3 - Qb1.f3)).toReal +
      ((schatten ℝ r hr1).gauge (Qa2.f3 - Qb2.f3)).toReal +
      ((schatten ℝ r hr1).gauge (Qa3.f3 - Qb3.f3)).toReal := by
    rw [hFa.2.2.1, hFb.2.2.1, show (Qa1.f3 + Qa2.f3 + Qa3.f3) - (Qb1.f3 + Qb2.f3 + Qb3.f3) =
        (Qa1.f3 - Qb1.f3) + (Qa2.f3 - Qb2.f3) + (Qa3.f3 - Qb3.f3) by abel]
    exact gauge_add3_toReal_le hr1 (Submodule.sub_mem _ sa1.2.2.2.1 sb1.2.2.2.1)
      (Submodule.sub_mem _ sa2.2.2.2.1 sb2.2.2.2.1) (Submodule.sub_mem _ sa3.2.2.2.1 sb3.2.2.2.1)
  have hb4 : ((schatten ℝ r hr1).gauge (Fa.f4 - Fb.f4)).toReal ≤
      ((schatten ℝ r hr1).gauge (Qa1.f4 - Qb1.f4)).toReal +
      ((schatten ℝ r hr1).gauge (Qa2.f4 - Qb2.f4)).toReal +
      ((schatten ℝ r hr1).gauge (Qa3.f4 - Qb3.f4)).toReal := by
    rw [hFa.2.2.2, hFb.2.2.2, show (Qa1.f4 + Qa2.f4 + Qa3.f4) - (Qb1.f4 + Qb2.f4 + Qb3.f4) =
        (Qa1.f4 - Qb1.f4) + (Qa2.f4 - Qb2.f4) + (Qa3.f4 - Qb3.f4) by abel]
    exact gauge_add3_toReal_le hr1 (Submodule.sub_mem _ sa1.2.2.2.2 sb1.2.2.2.2)
      (Submodule.sub_mem _ sa2.2.2.2.2 sb2.2.2.2.2) (Submodule.sub_mem _ sa3.2.2.2.2 sb3.2.2.2.2)
  rw [gaugeSubSum_def, gaugeSubSum_def, gaugeSubSum_def, gaugeSubSum_def]
  linarith

private lemma gauge_add3_bound_toReal {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {r : ℝ} (hr1 : 1 ≤ r) {D A B C : U →L[ℝ] V}
    (hD : D = A + B + C)
    (hA : IsSchatten r hr1 A) (hB : IsSchatten r hr1 B) (hC : IsSchatten r hr1 C)
    {a1 a2 a3 b1 b2 b3 rhs : ℝ}
    (hg1 : ((schatten ℝ r hr1).gauge A).toReal ≤ a1)
    (hg2 : ((schatten ℝ r hr1).gauge B).toReal ≤ a2)
    (hg3 : ((schatten ℝ r hr1).gauge C).toReal ≤ a3)
    (hb1 : a1 ≤ b1) (hb2 : a2 ≤ b2) (hb3 : a3 ≤ b3) (hrhs : b1 + b2 + b3 = rhs) :
    ((schatten ℝ r hr1).gauge D).toReal ≤ rhs := by
  subst hD
  exact ((gauge_add3_toReal_le hr1 hA hB hC).trans
    (add_le_add (add_le_add (hg1.trans hb1) (hg2.trans hb2)) (hg3.trans hb3))).trans_eq hrhs

private def diffK0 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jN jQ jM : ℕ) (r : ℝ) : ℝ :=
  diffCflat M * M.kDet jN * M.sk.const * dyadicFlatScale d r jN jQ jM

private lemma diffK0_nonneg {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jN jQ jM : ℕ) (r : ℝ) :
    0 ≤ diffK0 M jN jQ jM r := by
  unfold diffK0
  exact mul_nonneg (mul_nonneg (mul_nonneg (diffCflat_nonneg M) (M.hkDet_pos jN).le)
    (sk_const_nonneg M)) (dyadicFlatScale_nonneg d r jN jQ jM)

private def diffA0 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jN jQ jM : ℕ) (r : ℝ) : ℝ :=
  let S1b := M.C_S * M.amp1 jN
  let S2b := M.C_S * M.amp2 jN
  4 * diffK0 M jN jQ jM r * (S1b * S2b + S2b * M.C_m + S1b * M.C_m)

private def diffA1 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (θ r : ℝ) : ℝ :=
  let S1b := M.C_S * M.amp1 jN
  let S2b := M.C_S * M.amp2 jN
  let T0 := ass.C_theta θ * (ass.Theta0 jN) ^ θ
  let T1 := ass.C_theta θ * M.amp1 jN * (ass.Theta1 jN) ^ θ
  let T2 := ass.C_theta θ * M.amp2 jN * (ass.Theta2 jN) ^ θ
  4 * diffK0 M jN jQ jM r *
    ((S1b * S2b + T1 * S2b + S1b * T2) +
      (S2b * T0 + S2b * M.C_m + T2 * M.C_m) +
      (S1b * T0 + T1 * M.C_m + S1b * M.C_m))

private lemma diffA0_nonneg {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jN jQ jM : ℕ) (r : ℝ) :
    0 ≤ diffA0 M jN jQ jM r := by
  unfold diffA0
  have := diffK0_nonneg M jN jQ jM r
  have := M.hC_m_nonneg; have := M.hC_S_nonneg
  have := (M.hamp1_pos jN).le; have := (M.hamp2_pos jN).le
  positivity

private lemma diffA1_nonneg {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) (θ r : ℝ) :
    0 ≤ diffA1 M ass jN jQ jM θ r := by
  unfold diffA1
  have := diffK0_nonneg M jN jQ jM r
  have := M.hC_m_nonneg; have := M.hC_S_nonneg
  have := (M.hamp1_pos jN).le; have := (M.hamp2_pos jN).le
  have := ass.hC_theta_nonneg θ
  have := Real.rpow_nonneg (ass.hTheta0_nonneg jN) θ
  have := Real.rpow_nonneg (ass.hTheta1_nonneg jN) θ
  have := Real.rpow_nonneg (ass.hTheta2_nonneg jN) θ
  positivity

private lemma stateS1Adj_norm_le {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ)
    (u : ↥(TimeSimplex T)) :
    ‖stateS1Adj (stateOfModel M Λ jN jQ jM) u‖ ≤ M.C_S * M.amp1 jN := by
  rw [stateS1Adj_def, ContinuousLinearMap.adjoint.norm_map]
  exact (stateOfModel M Λ jN jQ jM).hS1_size ⟨u.1.2, stateS_mem.1⟩

private lemma stateS2Adj_norm_le {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ)
    (u : ↥(TimeSimplex T)) :
    ‖stateS2Adj (stateOfModel M Λ jN jQ jM) u‖ ≤ M.C_S * M.amp2 jN := by
  rw [stateS2Adj_def, ContinuousLinearMap.adjoint.norm_map]
  exact (stateOfModel M Λ jN jQ jM).hS2_size ⟨u.1.1, stateS_mem.2⟩

private lemma pullback_triple_unif_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ) {r δin : ℝ} (hr : 2 ≤ r)
    (hδin : 0 ≤ δin) (hge : M.cs.r1 * dyadicScale jN ≤ dyadicScale jL)
    (hm_unif : ∀ u ∈ TimeSimplex T,
      symbolNorm K jN jQ jM (fun x ↦ M.m (jL : GalerkinCutoff) jN jQ jM u x -
        M.m ⊤ jN jQ jM u x) ≤ δin)
    (hS1_unif : ∀ s ∈ Icc 0 T, ‖M.S1 (jL : GalerkinCutoff) jN s - M.S1 ⊤ jN s‖ ≤ δin)
    (hS2_unif : ∀ t ∈ Icc 0 T, ‖M.S2 (jL : GalerkinCutoff) jN t - M.S2 ⊤ jN t‖ ≤ δin)
    (u : ↥(TimeSimplex T)) :
    gaugeSubSum (one_le_two.trans hr)
      (statePullbackFlattening (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u)
      (statePullbackFlattening (stateOfModel M ⊤ jN jQ jM) u) ≤
      diffA0 M jN jQ jM r * δin := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  let stL := stateOfModel M (jL : GalerkinCutoff) jN jQ jM
  let stTop := stateOfModel M ⊤ jN jQ jM
  let k0 := diffK0 M jN jQ jM r
  let S1b := M.C_S * M.amp1 jN
  let S2b := M.C_S * M.amp2 jN
  have hS1b_nn : 0 ≤ S1b := mul_nonneg M.hC_S_nonneg (M.hamp1_pos jN).le
  have hS2b_nn : 0 ≤ S2b := mul_nonneg M.hC_S_nonneg (M.hamp2_pos jN).le
  have hS1_diff : ‖stateS1Adj stL u - stateS1Adj stTop u‖ ≤ δin := by
    rw [stateS1Adj_def, stateS1Adj_def, ← map_sub, ContinuousLinearMap.adjoint.norm_map]
    dsimp only [stL, stTop]; rw [stateOfModel_s1On, stateOfModel_s1On]
    exact hS1_unif u.1.2 stateS_mem.1
  have hS2_diff : ‖stateS2Adj stL u - stateS2Adj stTop u‖ ≤ δin := by
    rw [stateS2Adj_def, stateS2Adj_def, ← map_sub, ContinuousLinearMap.adjoint.norm_map]
    dsimp only [stL, stTop]; rw [stateOfModel_s2On, stateOfModel_s2On]
    exact hS2_unif u.1.1 stateS_mem.2
  have hdBase : maxFlatteningSchattenNorm r hr1 (diffBaseFlattening M jL jN jQ jM u) ≤
      k0 * δin := by
    have hb := (diffFlattening_schatten M jL jN jQ jM u hr).2
    have hpre : 0 ≤ diffCflat M * M.kDet jN * M.sk.const :=
      mul_nonneg (mul_nonneg (diffCflat_nonneg M) (M.hkDet_pos jN).le) (sk_const_nonneg M)
    exact hb.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm_unif u.1 u.2) hpre)
      (dyadicFlatScale_nonneg d r jN jQ jM)).trans_eq (by dsimp only [k0, diffK0]; ring))
  have hTop : maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop u) ≤ k0 * M.C_m :=
    (topStateBase_flat_bound M jN jQ jM u hr).trans_eq (by dsimp only [k0, diffK0]; ring)
  have hdec := pullback_triple_decomp_eq M jL jN jQ jM hge u
  have hS := isSchatten_diffPullbackQ M jL jN jQ jM u hr
  have hd_sch := hasFourFlatteningSchatten_iff.mp (diffFlattening_schatten M jL jN jQ jM u hr).1
  have ht_sch := hasFourFlatteningSchatten_iff.mp (stateBaseFlattening_schatten stTop u hr)
  have hq1 := gauge_pullback_le hr (diffBaseFlattening M jL jN jQ jM u) hd_sch.2
    (stateS1Adj stL u) (stateS2Adj stL u)
  have hq2 := gauge_pullback_le hr (stateBaseFlattening stTop u) ht_sch.2
    (stateS1Adj stL u - stateS1Adj stTop u) (stateS2Adj stL u)
  have hq3 := gauge_pullback_le hr (stateBaseFlattening stTop u) ht_sch.2
    (stateS1Adj stTop u) (stateS2Adj stL u - stateS2Adj stTop u)
  have hnn_d : 0 ≤ maxFlatteningSchattenNorm r hr1 (diffBaseFlattening M jL jN jQ jM u) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have hnn_t : 0 ≤ maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop u) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have hm1 : ‖stateS1Adj stL u‖ * ‖stateS2Adj stL u‖ *
      maxFlatteningSchattenNorm r hr1 (diffBaseFlattening M jL jN jQ jM u) ≤
      k0 * (S1b * S2b) * δin :=
    (mul_le_mul (mul_le_mul (stateS1Adj_norm_le M _ jN jQ jM u)
      (stateS2Adj_norm_le M _ jN jQ jM u) (norm_nonneg _) hS1b_nn) hdBase hnn_d
      (mul_nonneg hS1b_nn hS2b_nn)).trans_eq (by ring)
  have hm2 : ‖stateS1Adj stL u - stateS1Adj stTop u‖ * ‖stateS2Adj stL u‖ *
      maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop u) ≤
      k0 * (S2b * M.C_m) * δin :=
    (mul_le_mul (mul_le_mul hS1_diff (stateS2Adj_norm_le M _ jN jQ jM u) (norm_nonneg _) hδin)
      hTop hnn_t (mul_nonneg hδin hS2b_nn)).trans_eq (by ring)
  have hm3 : ‖stateS1Adj stTop u‖ * ‖stateS2Adj stL u - stateS2Adj stTop u‖ *
      maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop u) ≤
      k0 * (S1b * M.C_m) * δin :=
    (mul_le_mul (mul_le_mul (stateS1Adj_norm_le M _ jN jQ jM u) hS2_diff (norm_nonneg _) hS1b_nn)
      hTop hnn_t (mul_nonneg hS1b_nn hδin)).trans_eq (by ring)
  have hrhs : k0 * (S1b * S2b) * δin + k0 * (S2b * M.C_m) * δin + k0 * (S1b * M.C_m) * δin =
      k0 * (S1b * S2b + S2b * M.C_m + S1b * M.C_m) * δin := by ring
  have hg1 := gauge_add3_bound_toReal hr1
    ((subFourFlattening_f1 (statePullbackFlattening stL u)
      (statePullbackFlattening stTop u)).symm.trans hdec.1)
    (hasFourFlatteningSchatten_iff.mp hS.1).2.1
    (hasFourFlatteningSchatten_iff.mp hS.2.1).2.1
    (hasFourFlatteningSchatten_iff.mp hS.2.2).2.1
    hq1.1 hq2.1 hq3.1 hm1 hm2 hm3 hrhs
  have hg2 := gauge_add3_bound_toReal hr1
    ((subFourFlattening_f2 (statePullbackFlattening stL u)
      (statePullbackFlattening stTop u)).symm.trans hdec.2.1)
    (hasFourFlatteningSchatten_iff.mp hS.1).2.2.1
    (hasFourFlatteningSchatten_iff.mp hS.2.1).2.2.1
    (hasFourFlatteningSchatten_iff.mp hS.2.2).2.2.1
    hq1.2.1 hq2.2.1 hq3.2.1 hm1 hm2 hm3 hrhs
  have hg3 := gauge_add3_bound_toReal hr1
    ((subFourFlattening_f3 (statePullbackFlattening stL u)
      (statePullbackFlattening stTop u)).symm.trans hdec.2.2.1)
    (hasFourFlatteningSchatten_iff.mp hS.1).2.2.2.1
    (hasFourFlatteningSchatten_iff.mp hS.2.1).2.2.2.1
    (hasFourFlatteningSchatten_iff.mp hS.2.2).2.2.2.1
    hq1.2.2.1 hq2.2.2.1 hq3.2.2.1 hm1 hm2 hm3 hrhs
  have hg4 := gauge_add3_bound_toReal hr1
    ((subFourFlattening_f4 (statePullbackFlattening stL u)
      (statePullbackFlattening stTop u)).symm.trans hdec.2.2.2)
    (hasFourFlatteningSchatten_iff.mp hS.1).2.2.2.2
    (hasFourFlatteningSchatten_iff.mp hS.2.1).2.2.2.2
    (hasFourFlatteningSchatten_iff.mp hS.2.2).2.2.2.2
    hq1.2.2.2 hq2.2.2.2 hq3.2.2.2 hm1 hm2 hm3 hrhs
  rw [gaugeSubSum_def]
  exact (add_le_add (add_le_add (add_le_add hg1 hg2) hg3) hg4).trans_eq
    (by dsimp only [diffA0, k0, S1b, S2b]; ring)

private lemma norm_sub_adjoint4 {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A B C D : U →L[ℝ] V) :
    ‖(ContinuousLinearMap.adjoint A - ContinuousLinearMap.adjoint B) -
      (ContinuousLinearMap.adjoint C - ContinuousLinearMap.adjoint D)‖ =
      ‖(A - B) - (C - D)‖ := by
  rw [← map_sub ContinuousLinearMap.adjoint A B, ← map_sub ContinuousLinearMap.adjoint C D,
    ← map_sub ContinuousLinearMap.adjoint (A - B) (C - D), ContinuousLinearMap.adjoint.norm_map]

private lemma pullback_triple_Q1_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jL jN jQ jM : ℕ) {θ r δin : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ ass.theta0)
    (hr : 2 ≤ r) (_hδin : 0 ≤ δin) (u v : ↥(TimeSimplex T))
    (hm_hold : symbolNorm K jN jQ jM (fun x ↦
      (M.m (jL : GalerkinCutoff) jN jQ jM u.1 x - M.m ⊤ jN jQ jM u.1 x) -
      (M.m (jL : GalerkinCutoff) jN jQ jM v.1 x - M.m ⊤ jN jQ jM v.1 x)) ≤
      δin * (simplexDist u.1 v.1) ^ θ)
    (hm_unif_v : symbolNorm K jN jQ jM (fun x ↦
      M.m (jL : GalerkinCutoff) jN jQ jM v.1 x - M.m ⊤ jN jQ jM v.1 x) ≤ δin) :
    gaugeSubSum (one_le_two.trans hr)
        (diffPullbackQ1 M jL jN jQ jM u) (diffPullbackQ1 M jL jN jQ jM v) ≤
      4 * diffK0 M jN jQ jM r *
        ((M.C_S * M.amp1 jN) * (M.C_S * M.amp2 jN) +
          (ass.C_theta θ * M.amp1 jN * (ass.Theta1 jN) ^ θ) * (M.C_S * M.amp2 jN) +
          (M.C_S * M.amp1 jN) * (ass.C_theta θ * M.amp2 jN * (ass.Theta2 jN) ^ θ)) *
        δin * (simplexDist u.1 v.1) ^ θ := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  let stL := stateOfModel M (jL : GalerkinCutoff) jN jQ jM
  let k0 := diffK0 M jN jQ jM r
  let S1b := M.C_S * M.amp1 jN; let S2b := M.C_S * M.amp2 jN
  let T1 := ass.C_theta θ * M.amp1 jN * (ass.Theta1 jN) ^ θ
  let T2 := ass.C_theta θ * M.amp2 jN * (ass.Theta2 jN) ^ θ
  have hS1b_nn : 0 ≤ S1b := mul_nonneg M.hC_S_nonneg (M.hamp1_pos jN).le
  have hS2b_nn : 0 ≤ S2b := mul_nonneg M.hC_S_nonneg (M.hamp2_pos jN).le
  have hT1_nn : 0 ≤ T1 := mul_nonneg (mul_nonneg (ass.hC_theta_nonneg θ) (M.hamp1_pos jN).le)
    (Real.rpow_nonneg (ass.hTheta1_nonneg jN) θ)
  have hT2_nn : 0 ≤ T2 := mul_nonneg (mul_nonneg (ass.hC_theta_nonneg θ) (M.hamp2_pos jN).le)
    (Real.rpow_nonneg (ass.hTheta2_nonneg jN) θ)
  have hdist_nn : 0 ≤ (simplexDist u.1 v.1) ^ θ := by rw [simplexDist_apply]; positivity
  have hdu := (hasFourFlatteningSchatten_iff.mp
    (diffFlattening_schatten M jL jN jQ jM u hr).1).2
  have hdv := (hasFourFlatteningSchatten_iff.mp
    (diffFlattening_schatten M jL jN jQ jM v hr).1).2
  have hg := gaugeSubSum_pullback_sub_le hr (diffBaseFlattening M jL jN jQ jM u)
    (diffBaseFlattening M jL jN jQ jM v) hdu hdv
    (stateS1Adj stL u) (stateS1Adj stL v) (stateS2Adj stL u) (stateS2Adj stL v)
  have hdBase_hold : maxFlatteningSchattenNorm r hr1
      (subFourFlattening (diffBaseFlattening M jL jN jQ jM u)
        (diffBaseFlattening M jL jN jQ jM v)) ≤ k0 * (δin * (simplexDist u.1 v.1) ^ θ) := by
    have hpre : 0 ≤ diffCflat M * M.kDet jN * M.sk.const :=
      mul_nonneg (mul_nonneg (diffCflat_nonneg M) (M.hkDet_pos jN).le) (sk_const_nonneg M)
    exact (diffFlattening_sub_bound M jL jN jQ jM u v hr).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_hold hpre)
        (dyadicFlatScale_nonneg d r jN jQ jM)).trans_eq (by dsimp only [k0, diffK0]; ring))
  have hdBase_unif : maxFlatteningSchattenNorm r hr1 (diffBaseFlattening M jL jN jQ jM v) ≤
      k0 * δin := by
    have hpre : 0 ≤ diffCflat M * M.kDet jN * M.sk.const :=
      mul_nonneg (mul_nonneg (diffCflat_nonneg M) (M.hkDet_pos jN).le) (sk_const_nonneg M)
    exact (diffFlattening_schatten M jL jN jQ jM v hr).2.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_unif_v hpre)
        (dyadicFlatScale_nonneg d r jN jQ jM)).trans_eq (by dsimp only [k0, diffK0]; ring))
  have hS1_inc : ‖stateS1Adj stL u - stateS1Adj stL v‖ ≤ T1 * (simplexDist u.1 v.1) ^ θ := by
    rw [stateS1Adj_def, stateS1Adj_def, ← map_sub, ContinuousLinearMap.adjoint.norm_map]
    dsimp only [stL]; rw [stateOfModel_s1On]
    have hd2 : |u.1.2 - v.1.2| ^ θ ≤ (simplexDist u.1 v.1) ^ θ :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by rw [simplexDist_apply]; linarith [abs_nonneg (u.1.1 - v.1.1)]) hθ_pos.le
    exact (ass.S1_inc hθ_pos hθ_le _ jN u.1.2 stateS_mem.1 v.1.2 stateS_mem.1).trans
      (mul_le_mul_of_nonneg_left hd2 hT1_nn)
  have hS2_inc : ‖stateS2Adj stL u - stateS2Adj stL v‖ ≤ T2 * (simplexDist u.1 v.1) ^ θ := by
    rw [stateS2Adj_def, stateS2Adj_def, ← map_sub, ContinuousLinearMap.adjoint.norm_map]
    dsimp only [stL]; rw [stateOfModel_s2On]
    have hd1 : |u.1.1 - v.1.1| ^ θ ≤ (simplexDist u.1 v.1) ^ θ :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by rw [simplexDist_apply]; linarith [abs_nonneg (u.1.2 - v.1.2)]) hθ_pos.le
    exact (ass.S2_inc hθ_pos hθ_le _ jN u.1.1 stateS_mem.2 v.1.1 stateS_mem.2).trans
      (mul_le_mul_of_nonneg_left hd1 hT2_nn)
  have hnn_d : 0 ≤ maxFlatteningSchattenNorm r hr1
      (subFourFlattening (diffBaseFlattening M jL jN jQ jM u)
        (diffBaseFlattening M jL jN jQ jM v)) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have hnn_dv : 0 ≤ maxFlatteningSchattenNorm r hr1 (diffBaseFlattening M jL jN jQ jM v) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have t1 : ‖stateS1Adj stL u‖ * ‖stateS2Adj stL u‖ * maxFlatteningSchattenNorm r hr1
      (subFourFlattening (diffBaseFlattening M jL jN jQ jM u)
        (diffBaseFlattening M jL jN jQ jM v)) ≤
      k0 * (S1b * S2b) * δin * (simplexDist u.1 v.1) ^ θ :=
    (mul_le_mul (mul_le_mul (stateS1Adj_norm_le M _ jN jQ jM u)
      (stateS2Adj_norm_le M _ jN jQ jM u) (norm_nonneg _) hS1b_nn) hdBase_hold hnn_d
      (mul_nonneg hS1b_nn hS2b_nn)).trans_eq (by ring)
  have t2 : ‖stateS1Adj stL u - stateS1Adj stL v‖ * ‖stateS2Adj stL u‖ *
      maxFlatteningSchattenNorm r hr1 (diffBaseFlattening M jL jN jQ jM v) ≤
      k0 * (T1 * S2b) * δin * (simplexDist u.1 v.1) ^ θ :=
    (mul_le_mul (mul_le_mul hS1_inc (stateS2Adj_norm_le M _ jN jQ jM u) (norm_nonneg _)
      (mul_nonneg hT1_nn hdist_nn)) hdBase_unif hnn_dv
      (mul_nonneg (mul_nonneg hT1_nn hdist_nn) hS2b_nn)).trans_eq (by ring)
  have t3 : ‖stateS1Adj stL v‖ * ‖stateS2Adj stL u - stateS2Adj stL v‖ *
      maxFlatteningSchattenNorm r hr1 (diffBaseFlattening M jL jN jQ jM v) ≤
      k0 * (S1b * T2) * δin * (simplexDist u.1 v.1) ^ θ :=
    (mul_le_mul (mul_le_mul (stateS1Adj_norm_le M _ jN jQ jM v) hS2_inc (norm_nonneg _) hS1b_nn)
      hdBase_unif hnn_dv (mul_nonneg hS1b_nn (mul_nonneg hT2_nn hdist_nn))).trans_eq (by ring)
  exact hg.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) t3)
    (by norm_num)).trans_eq (by dsimp only [k0, S1b, S2b, T1, T2]; ring))

private lemma norm_sub_adjoint2 {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A B : U →L[ℝ] V) :
    ‖ContinuousLinearMap.adjoint A - ContinuousLinearMap.adjoint B‖ = ‖A - B‖ := by
  rw [← map_sub ContinuousLinearMap.adjoint A B, ContinuousLinearMap.adjoint.norm_map]

private lemma stateS1Adj_sub_norm_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ₁ Λ₂ : GalerkinCutoff) (jN jQ jM : ℕ)
    (u v : ↥(TimeSimplex T)) :
    ‖stateS1Adj (stateOfModel M Λ₁ jN jQ jM) u -
        stateS1Adj (stateOfModel M Λ₂ jN jQ jM) v‖ =
      ‖M.S1 Λ₁ jN u.1.2 - M.S1 Λ₂ jN v.1.2‖ := by
  have h1 : stateS1Adj (stateOfModel M Λ₁ jN jQ jM) u =
      ContinuousLinearMap.adjoint (M.S1 Λ₁ jN u.1.2) := by
    rw [stateS1Adj_def, stateOfModel_s1On]
  have h2 : stateS1Adj (stateOfModel M Λ₂ jN jQ jM) v =
      ContinuousLinearMap.adjoint (M.S1 Λ₂ jN v.1.2) := by
    rw [stateS1Adj_def, stateOfModel_s1On]
  exact (congrArg norm (congrArg₂ (· - ·) h1 h2)).trans (norm_sub_adjoint2 _ _)

private lemma stateS2Adj_sub_norm_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ₁ Λ₂ : GalerkinCutoff) (jN jQ jM : ℕ)
    (u v : ↥(TimeSimplex T)) :
    ‖stateS2Adj (stateOfModel M Λ₁ jN jQ jM) u -
        stateS2Adj (stateOfModel M Λ₂ jN jQ jM) v‖ =
      ‖M.S2 Λ₁ jN u.1.1 - M.S2 Λ₂ jN v.1.1‖ := by
  have h1 : stateS2Adj (stateOfModel M Λ₁ jN jQ jM) u =
      ContinuousLinearMap.adjoint (M.S2 Λ₁ jN u.1.1) := by
    rw [stateS2Adj_def, stateOfModel_s2On]
  have h2 : stateS2Adj (stateOfModel M Λ₂ jN jQ jM) v =
      ContinuousLinearMap.adjoint (M.S2 Λ₂ jN v.1.1) := by
    rw [stateS2Adj_def, stateOfModel_s2On]
  exact (congrArg norm (congrArg₂ (· - ·) h1 h2)).trans (norm_sub_adjoint2 _ _)

private lemma stateS1Adj_diff_inc_norm_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (u v : ↥(TimeSimplex T)) :
    ‖(stateS1Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u -
          stateS1Adj (stateOfModel M ⊤ jN jQ jM) u) -
        (stateS1Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) v -
          stateS1Adj (stateOfModel M ⊤ jN jQ jM) v)‖ =
      ‖(M.S1 (jL : GalerkinCutoff) jN u.1.2 - M.S1 ⊤ jN u.1.2) -
        (M.S1 (jL : GalerkinCutoff) jN v.1.2 - M.S1 ⊤ jN v.1.2)‖ := by
  have hLu : stateS1Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u =
      ContinuousLinearMap.adjoint (M.S1 (jL : GalerkinCutoff) jN u.1.2) := by
    rw [stateS1Adj_def, stateOfModel_s1On]
  have hTu : stateS1Adj (stateOfModel M ⊤ jN jQ jM) u =
      ContinuousLinearMap.adjoint (M.S1 ⊤ jN u.1.2) := by
    rw [stateS1Adj_def, stateOfModel_s1On]
  have hLv : stateS1Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) v =
      ContinuousLinearMap.adjoint (M.S1 (jL : GalerkinCutoff) jN v.1.2) := by
    rw [stateS1Adj_def, stateOfModel_s1On]
  have hTv : stateS1Adj (stateOfModel M ⊤ jN jQ jM) v =
      ContinuousLinearMap.adjoint (M.S1 ⊤ jN v.1.2) := by
    rw [stateS1Adj_def, stateOfModel_s1On]
  exact (congrArg norm (congrArg₂ (· - ·) (congrArg₂ (· - ·) hLu hTu)
    (congrArg₂ (· - ·) hLv hTv))).trans (norm_sub_adjoint4 _ _ _ _)

private lemma stateS2Adj_diff_inc_norm_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jL jN jQ jM : ℕ)
    (u v : ↥(TimeSimplex T)) :
    ‖(stateS2Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u -
          stateS2Adj (stateOfModel M ⊤ jN jQ jM) u) -
        (stateS2Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) v -
          stateS2Adj (stateOfModel M ⊤ jN jQ jM) v)‖ =
      ‖(M.S2 (jL : GalerkinCutoff) jN u.1.1 - M.S2 ⊤ jN u.1.1) -
        (M.S2 (jL : GalerkinCutoff) jN v.1.1 - M.S2 ⊤ jN v.1.1)‖ := by
  have hLu : stateS2Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u =
      ContinuousLinearMap.adjoint (M.S2 (jL : GalerkinCutoff) jN u.1.1) := by
    rw [stateS2Adj_def, stateOfModel_s2On]
  have hTu : stateS2Adj (stateOfModel M ⊤ jN jQ jM) u =
      ContinuousLinearMap.adjoint (M.S2 ⊤ jN u.1.1) := by
    rw [stateS2Adj_def, stateOfModel_s2On]
  have hLv : stateS2Adj (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) v =
      ContinuousLinearMap.adjoint (M.S2 (jL : GalerkinCutoff) jN v.1.1) := by
    rw [stateS2Adj_def, stateOfModel_s2On]
  have hTv : stateS2Adj (stateOfModel M ⊤ jN jQ jM) v =
      ContinuousLinearMap.adjoint (M.S2 ⊤ jN v.1.1) := by
    rw [stateS2Adj_def, stateOfModel_s2On]
  exact (congrArg norm (congrArg₂ (· - ·) (congrArg₂ (· - ·) hLu hTu)
    (congrArg₂ (· - ·) hLv hTv))).trans (norm_sub_adjoint4 _ _ _ _)

private lemma pullback_triple_Q2_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jL jN jQ jM : ℕ) {θ r δin : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ ass.theta0)
    (hr : 2 ≤ r) (hδin : 0 ≤ δin) (u v : ↥(TimeSimplex T))
    (hS1_unif : ∀ s ∈ Icc 0 T, ‖M.S1 (jL : GalerkinCutoff) jN s - M.S1 ⊤ jN s‖ ≤ δin)
    (hS1_hold : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T,
      ‖(M.S1 (jL : GalerkinCutoff) jN s₁ - M.S1 ⊤ jN s₁) -
        (M.S1 (jL : GalerkinCutoff) jN s₂ - M.S1 ⊤ jN s₂)‖ ≤ δin * |s₁ - s₂| ^ θ) :
    gaugeSubSum (one_le_two.trans hr)
        (diffPullbackQ2 M jL jN jQ jM u) (diffPullbackQ2 M jL jN jQ jM v) ≤
      4 * diffK0 M jN jQ jM r *
        ((M.C_S * M.amp2 jN) * (ass.C_theta θ * (ass.Theta0 jN) ^ θ) +
          (M.C_S * M.amp2 jN) * M.C_m +
          (ass.C_theta θ * M.amp2 jN * (ass.Theta2 jN) ^ θ) * M.C_m) *
        δin * (simplexDist u.1 v.1) ^ θ := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  let stL := stateOfModel M (jL : GalerkinCutoff) jN jQ jM
  let stTop := stateOfModel M ⊤ jN jQ jM
  let k0 := diffK0 M jN jQ jM r
  let S2b := M.C_S * M.amp2 jN
  let T0 := ass.C_theta θ * (ass.Theta0 jN) ^ θ
  let T2 := ass.C_theta θ * M.amp2 jN * (ass.Theta2 jN) ^ θ
  have hS2b_nn : 0 ≤ S2b := mul_nonneg M.hC_S_nonneg (M.hamp2_pos jN).le
  have hT2_nn : 0 ≤ T2 := mul_nonneg (mul_nonneg (ass.hC_theta_nonneg θ) (M.hamp2_pos jN).le)
    (Real.rpow_nonneg (ass.hTheta2_nonneg jN) θ)
  have hdist_nn : 0 ≤ (simplexDist u.1 v.1) ^ θ := by rw [simplexDist_apply]; positivity
  have htu := (hasFourFlatteningSchatten_iff.mp (stateBaseFlattening_schatten stTop u hr)).2
  have htv := (hasFourFlatteningSchatten_iff.mp (stateBaseFlattening_schatten stTop v hr)).2
  have hg := gaugeSubSum_pullback_sub_le hr (stateBaseFlattening stTop u)
    (stateBaseFlattening stTop v) htu htv
    (stateS1Adj stL u - stateS1Adj stTop u) (stateS1Adj stL v - stateS1Adj stTop v)
    (stateS2Adj stL u) (stateS2Adj stL v)
  have hS1_du : ‖stateS1Adj stL u - stateS1Adj stTop u‖ ≤ δin :=
    (stateS1Adj_sub_norm_eq M (jL : GalerkinCutoff) ⊤ jN jQ jM u u).trans_le
      (hS1_unif u.1.2 stateS_mem.1)
  have hS1_dv : ‖stateS1Adj stL v - stateS1Adj stTop v‖ ≤ δin :=
    (stateS1Adj_sub_norm_eq M (jL : GalerkinCutoff) ⊤ jN jQ jM v v).trans_le
      (hS1_unif v.1.2 stateS_mem.1)
  have hS1_dh : ‖(stateS1Adj stL u - stateS1Adj stTop u) -
      (stateS1Adj stL v - stateS1Adj stTop v)‖ ≤ δin * (simplexDist u.1 v.1) ^ θ := by
    have hd2 : |u.1.2 - v.1.2| ^ θ ≤ (simplexDist u.1 v.1) ^ θ :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by rw [simplexDist_apply]; linarith [abs_nonneg (u.1.1 - v.1.1)]) hθ_pos.le
    exact (stateS1Adj_diff_inc_norm_eq M jL jN jQ jM u v).trans_le
      ((hS1_hold u.1.2 stateS_mem.1 v.1.2 stateS_mem.1).trans
        (mul_le_mul_of_nonneg_left hd2 hδin))
  have hS2_inc : ‖stateS2Adj stL u - stateS2Adj stL v‖ ≤ T2 * (simplexDist u.1 v.1) ^ θ := by
    have hd1 : |u.1.1 - v.1.1| ^ θ ≤ (simplexDist u.1 v.1) ^ θ :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by rw [simplexDist_apply]; linarith [abs_nonneg (u.1.2 - v.1.2)]) hθ_pos.le
    exact (stateS2Adj_sub_norm_eq M (jL : GalerkinCutoff) (jL : GalerkinCutoff)
        jN jQ jM u v).trans_le
      ((ass.S2_inc hθ_pos hθ_le _ jN u.1.1 stateS_mem.2 v.1.1 stateS_mem.2).trans
        (mul_le_mul_of_nonneg_left hd1 hT2_nn))
  have hTop_hold : maxFlatteningSchattenNorm r hr1
      (subFourFlattening (stateBaseFlattening stTop u) (stateBaseFlattening stTop v)) ≤
      k0 * (T0 * (simplexDist u.1 v.1) ^ θ) :=
    (topStateBase_sub_flat_bound M ass jN jQ jM u v hθ_pos hθ_le hr).trans_eq
      (by dsimp only [k0, T0, diffK0]; ring)
  have hTop_unif : maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop v) ≤ k0 * M.C_m :=
    (topStateBase_flat_bound M jN jQ jM v hr).trans_eq (by dsimp only [k0, diffK0]; ring)
  have hnn_t : 0 ≤ maxFlatteningSchattenNorm r hr1
      (subFourFlattening (stateBaseFlattening stTop u) (stateBaseFlattening stTop v)) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have hnn_tv : 0 ≤ maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop v) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have t1 : ‖stateS1Adj stL u - stateS1Adj stTop u‖ * ‖stateS2Adj stL u‖ *
      maxFlatteningSchattenNorm r hr1 (subFourFlattening (stateBaseFlattening stTop u)
        (stateBaseFlattening stTop v)) ≤ k0 * (S2b * T0) * δin * (simplexDist u.1 v.1) ^ θ :=
    (mul_le_mul (mul_le_mul hS1_du (stateS2Adj_norm_le M _ jN jQ jM u) (norm_nonneg _) hδin)
      hTop_hold hnn_t (mul_nonneg hδin hS2b_nn)).trans_eq (by ring)
  have t2 : ‖(stateS1Adj stL u - stateS1Adj stTop u) -
        (stateS1Adj stL v - stateS1Adj stTop v)‖ * ‖stateS2Adj stL u‖ *
      maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop v) ≤
      k0 * (S2b * M.C_m) * δin * (simplexDist u.1 v.1) ^ θ :=
    (mul_le_mul (mul_le_mul hS1_dh (stateS2Adj_norm_le M _ jN jQ jM u) (norm_nonneg _)
      (mul_nonneg hδin hdist_nn)) hTop_unif hnn_tv
      (mul_nonneg (mul_nonneg hδin hdist_nn) hS2b_nn)).trans_eq (by ring)
  have t3 : ‖stateS1Adj stL v - stateS1Adj stTop v‖ * ‖stateS2Adj stL u - stateS2Adj stL v‖ *
      maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop v) ≤
      k0 * (T2 * M.C_m) * δin * (simplexDist u.1 v.1) ^ θ :=
    (mul_le_mul (mul_le_mul hS1_dv hS2_inc (norm_nonneg _) hδin) hTop_unif hnn_tv
      (mul_nonneg hδin (mul_nonneg hT2_nn hdist_nn))).trans_eq (by ring)
  exact hg.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) t3)
    (by norm_num)).trans_eq (by dsimp only [k0, S2b, T0, T2]; ring))

private lemma pullback_triple_Q3_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jL jN jQ jM : ℕ) {θ r δin : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ ass.theta0)
    (hr : 2 ≤ r) (hδin : 0 ≤ δin) (u v : ↥(TimeSimplex T))
    (hS2_unif : ∀ t ∈ Icc 0 T, ‖M.S2 (jL : GalerkinCutoff) jN t - M.S2 ⊤ jN t‖ ≤ δin)
    (hS2_hold : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      ‖(M.S2 (jL : GalerkinCutoff) jN t₁ - M.S2 ⊤ jN t₁) -
        (M.S2 (jL : GalerkinCutoff) jN t₂ - M.S2 ⊤ jN t₂)‖ ≤ δin * |t₁ - t₂| ^ θ) :
    gaugeSubSum (one_le_two.trans hr)
        (diffPullbackQ3 M jL jN jQ jM u) (diffPullbackQ3 M jL jN jQ jM v) ≤
      4 * diffK0 M jN jQ jM r *
        ((M.C_S * M.amp1 jN) * (ass.C_theta θ * (ass.Theta0 jN) ^ θ) +
          (ass.C_theta θ * M.amp1 jN * (ass.Theta1 jN) ^ θ) * M.C_m +
          (M.C_S * M.amp1 jN) * M.C_m) *
        δin * (simplexDist u.1 v.1) ^ θ := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  let stL := stateOfModel M (jL : GalerkinCutoff) jN jQ jM
  let stTop := stateOfModel M ⊤ jN jQ jM
  let k0 := diffK0 M jN jQ jM r
  let S1b := M.C_S * M.amp1 jN
  let T0 := ass.C_theta θ * (ass.Theta0 jN) ^ θ
  let T1 := ass.C_theta θ * M.amp1 jN * (ass.Theta1 jN) ^ θ
  have hS1b_nn : 0 ≤ S1b := mul_nonneg M.hC_S_nonneg (M.hamp1_pos jN).le
  have hT1_nn : 0 ≤ T1 := mul_nonneg (mul_nonneg (ass.hC_theta_nonneg θ) (M.hamp1_pos jN).le)
    (Real.rpow_nonneg (ass.hTheta1_nonneg jN) θ)
  have hdist_nn : 0 ≤ (simplexDist u.1 v.1) ^ θ := by rw [simplexDist_apply]; positivity
  have htu := (hasFourFlatteningSchatten_iff.mp (stateBaseFlattening_schatten stTop u hr)).2
  have htv := (hasFourFlatteningSchatten_iff.mp (stateBaseFlattening_schatten stTop v hr)).2
  have hg := gaugeSubSum_pullback_sub_le hr (stateBaseFlattening stTop u)
    (stateBaseFlattening stTop v) htu htv
    (stateS1Adj stTop u) (stateS1Adj stTop v)
    (stateS2Adj stL u - stateS2Adj stTop u) (stateS2Adj stL v - stateS2Adj stTop v)
  have hS2_du : ‖stateS2Adj stL u - stateS2Adj stTop u‖ ≤ δin :=
    (stateS2Adj_sub_norm_eq M (jL : GalerkinCutoff) ⊤ jN jQ jM u u).trans_le
      (hS2_unif u.1.1 stateS_mem.2)
  have hS2_dv : ‖stateS2Adj stL v - stateS2Adj stTop v‖ ≤ δin :=
    (stateS2Adj_sub_norm_eq M (jL : GalerkinCutoff) ⊤ jN jQ jM v v).trans_le
      (hS2_unif v.1.1 stateS_mem.2)
  have hS2_dh : ‖(stateS2Adj stL u - stateS2Adj stTop u) -
      (stateS2Adj stL v - stateS2Adj stTop v)‖ ≤ δin * (simplexDist u.1 v.1) ^ θ := by
    have hd1 : |u.1.1 - v.1.1| ^ θ ≤ (simplexDist u.1 v.1) ^ θ :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by rw [simplexDist_apply]; linarith [abs_nonneg (u.1.2 - v.1.2)]) hθ_pos.le
    exact (stateS2Adj_diff_inc_norm_eq M jL jN jQ jM u v).trans_le
      ((hS2_hold u.1.1 stateS_mem.2 v.1.1 stateS_mem.2).trans
        (mul_le_mul_of_nonneg_left hd1 hδin))
  have hS1_inc : ‖stateS1Adj stTop u - stateS1Adj stTop v‖ ≤ T1 * (simplexDist u.1 v.1) ^ θ := by
    have hd2 : |u.1.2 - v.1.2| ^ θ ≤ (simplexDist u.1 v.1) ^ θ :=
      Real.rpow_le_rpow (abs_nonneg _)
        (by rw [simplexDist_apply]; linarith [abs_nonneg (u.1.1 - v.1.1)]) hθ_pos.le
    exact (stateS1Adj_sub_norm_eq M ⊤ ⊤ jN jQ jM u v).trans_le
      ((ass.S1_inc hθ_pos hθ_le _ jN u.1.2 stateS_mem.1 v.1.2 stateS_mem.1).trans
        (mul_le_mul_of_nonneg_left hd2 hT1_nn))
  have hTop_hold : maxFlatteningSchattenNorm r hr1
      (subFourFlattening (stateBaseFlattening stTop u) (stateBaseFlattening stTop v)) ≤
      k0 * (T0 * (simplexDist u.1 v.1) ^ θ) :=
    (topStateBase_sub_flat_bound M ass jN jQ jM u v hθ_pos hθ_le hr).trans_eq
      (by dsimp only [k0, T0, diffK0]; ring)
  have hTop_unif : maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop v) ≤ k0 * M.C_m :=
    (topStateBase_flat_bound M jN jQ jM v hr).trans_eq (by dsimp only [k0, diffK0]; ring)
  have hnn_t : 0 ≤ maxFlatteningSchattenNorm r hr1
      (subFourFlattening (stateBaseFlattening stTop u) (stateBaseFlattening stTop v)) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have hnn_tv : 0 ≤ maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop v) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have t1 : ‖stateS1Adj stTop u‖ * ‖stateS2Adj stL u - stateS2Adj stTop u‖ *
      maxFlatteningSchattenNorm r hr1 (subFourFlattening (stateBaseFlattening stTop u)
        (stateBaseFlattening stTop v)) ≤ k0 * (S1b * T0) * δin * (simplexDist u.1 v.1) ^ θ :=
    (mul_le_mul (mul_le_mul (stateS1Adj_norm_le M _ jN jQ jM u) hS2_du (norm_nonneg _) hS1b_nn)
      hTop_hold hnn_t (mul_nonneg hS1b_nn hδin)).trans_eq (by ring)
  have t2 : ‖stateS1Adj stTop u - stateS1Adj stTop v‖ *
        ‖stateS2Adj stL u - stateS2Adj stTop u‖ *
      maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop v) ≤
      k0 * (T1 * M.C_m) * δin * (simplexDist u.1 v.1) ^ θ :=
    (mul_le_mul (mul_le_mul hS1_inc hS2_du (norm_nonneg _) (mul_nonneg hT1_nn hdist_nn))
      hTop_unif hnn_tv (mul_nonneg (mul_nonneg hT1_nn hdist_nn) hδin)).trans_eq (by ring)
  have t3 : ‖stateS1Adj stTop v‖ * ‖(stateS2Adj stL u - stateS2Adj stTop u) -
        (stateS2Adj stL v - stateS2Adj stTop v)‖ *
      maxFlatteningSchattenNorm r hr1 (stateBaseFlattening stTop v) ≤
      k0 * (S1b * M.C_m) * δin * (simplexDist u.1 v.1) ^ θ :=
    (mul_le_mul (mul_le_mul (stateS1Adj_norm_le M _ jN jQ jM v) hS2_dh (norm_nonneg _) hS1b_nn)
      hTop_unif hnn_tv (mul_nonneg hS1b_nn (mul_nonneg hδin hdist_nn))).trans_eq (by ring)
  exact hg.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) t3)
    (by norm_num)).trans_eq (by dsimp only [k0, S1b, T0, T1]; ring))

/-- Uniform and `θ`-Hölder three-term pullback telescope bounds for the cutoff difference
`stateOfModel M (jL : GalerkinCutoff) jN jQ jM` vs `stateOfModel M ⊤ jN jQ jM` along `jL → ∞`.
-/
lemma pullback_triple_bounds {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) {θ r : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ ass.theta0) (hr : 2 ≤ r) :
    ∃ A0 A1 : ℝ, 0 ≤ A0 ∧ 0 ≤ A1 ∧
      ∀ {δin : ℝ}, 0 < δin → ∀ᶠ jL : ℕ in atTop,
        (∀ u : ↥(TimeSimplex T),
          gaugeSubSum (one_le_two.trans hr)
            (statePullbackFlattening (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u)
            (statePullbackFlattening (stateOfModel M ⊤ jN jQ jM) u) ≤ A0 * δin) ∧
        (∀ u v : ↥(TimeSimplex T),
          gaugeSubSum (one_le_two.trans hr)
            (subFourFlattening
              (statePullbackFlattening (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) u)
              (statePullbackFlattening (stateOfModel M ⊤ jN jQ jM) u))
            (subFourFlattening
              (statePullbackFlattening (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) v)
              (statePullbackFlattening (stateOfModel M ⊤ jN jQ jM) v)) ≤
            A1 * δin * (simplexDist u.1 v.1) ^ θ) := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  refine ⟨diffA0 M jN jQ jM r, diffA1 M ass jN jQ jM θ r,
    diffA0_nonneg M jN jQ jM r, diffA1_nonneg M ass jN jQ jM θ r, fun {δin} hδin ↦ ?_⟩
  obtain ⟨jL0, hjL0⟩ :=
    pow_unbounded_of_one_lt (M.cs.r1 * dyadicScale jN) (by norm_num : (1 : ℝ) < 2)
  have h_ge : ∀ᶠ jL : ℕ in atTop, M.cs.r1 * dyadicScale jN ≤ dyadicScale jL :=
    eventually_atTop.mpr ⟨jL0, fun jL hjL ↦ by
      have hpow : (2 : ℝ) ^ jL0 ≤ dyadicScale jL := by
        rw [dyadicScale_apply]; exact pow_le_pow_right₀ (by norm_num) hjL
      linarith⟩
  filter_upwards [h_ge, ass.m_conv_unif jN jQ jM δin hδin,
    ass.m_conv_holder hθ_pos hθ_le jN jQ jM δin hδin,
    ass.S1_conv_unif jN δin hδin, ass.S1_conv_holder hθ_pos hθ_le jN δin hδin,
    ass.S2_conv_unif jN δin hδin, ass.S2_conv_holder hθ_pos hθ_le jN δin hδin] with
    jL hge hm_unif hm_hold hS1_unif hS1_hold hS2_unif hS2_hold
  refine ⟨fun u ↦ pullback_triple_unif_bound M jL jN jQ jM hr hδin.le hge
    hm_unif hS1_unif hS2_unif u, fun u v ↦ ?_⟩
  have hdec_u := pullback_triple_decomp_eq M jL jN jQ jM hge u
  have hdec_v := pullback_triple_decomp_eq M jL jN jQ jM hge v
  have hSu := isSchatten_diffPullbackQ M jL jN jQ jM u hr
  have hSv := isSchatten_diffPullbackQ M jL jN jQ jM v hr
  have h3sum := gaugeSubSum_add3_le hr1 hdec_u hdec_v hSu.1 hSu.2.1 hSu.2.2 hSv.1 hSv.2.1 hSv.2.2
  have hQ1 := pullback_triple_Q1_bound M ass jL jN jQ jM hθ_pos hθ_le hr hδin.le u v
    (hm_hold u.1 u.2 v.1 v.2) (hm_unif v.1 v.2)
  have hQ2 := pullback_triple_Q2_bound M ass jL jN jQ jM hθ_pos hθ_le hr hδin.le u v
    hS1_unif hS1_hold
  have hQ3 := pullback_triple_Q3_bound M ass jL jN jQ jM hθ_pos hθ_le hr hδin.le u v
    hS2_unif hS2_hold
  exact h3sum.trans ((add_le_add (add_le_add hQ1 hQ2) hQ3).trans_eq (by dsimp only [diffA1]; ring))


end Papers.arxiv_2606_26065
