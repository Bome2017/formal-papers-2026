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
public import Papers.arxiv_2606_26065.TimeLiftPaths
public import Papers.arxiv_2606_26065.TimeLiftSetup
public import Papers.arxiv_2606_26065.TimeLiftStateBounds

import Papers.arxiv_2606_26065.CompactOperatorExtension
import Papers.arxiv_2606_26065.FourFlatteningExtension
import Papers.arxiv_2606_26065.TimeChaining
import Papers.arxiv_2606_26065.TimeLiftCutoffTelescope
import Papers.arxiv_2606_26065.WickChaosExtension
import TauCeti.Analysis.OperatorIdeal.Family.Schatten

/-!
# Fixed-Block `L^p(Ω; C(Δ_T; 𝔏))` Cutoff Convergence (`\eqref{eq:fixed-block-conv}`)

Formalizes the cutoff convergence statement `\eqref{eq:fixed-block-conv}` of Theorem `thm:block`
for both decoupled second-chaos blocks (`decoupledBlockPath`) and completely Wick-centered
same-family blocks (`wickBlockPath`), independently of `GalerkinFiniteStateCondition`.

## Main declarations

* `Papers.arxiv_2606_26065.tendsto_decoupledBlockPath_cutoff`: fixed-triple `L^p(Ω; C(Δ_T; 𝔏))`
  convergence `decoupledBlockPath ... (jL : GalerkinCutoff) → decoupledBlockPath ... ⊤`
  (`\eqref{eq:fixed-block-conv}`, decoupled case).
* `Papers.arxiv_2606_26065.tendsto_wickBlockPath_cutoff`: fixed-triple `L^p(Ω; C(Δ_T; 𝔏))`
  convergence `wickBlockPath ... (jL : GalerkinCutoff) → wickBlockPath ... ⊤`
  (`\eqref{eq:fixed-block-conv}`, Wick-centered case).

## Source correspondence

Formalizes `\eqref{eq:fixed-block-conv}` in Theorem `\label{thm:block}` (`zgq123456.tex:855-860`,
`908`) of `zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.OperatorIdealFamily
open TopologicalSpace (SeparableSpace)

namespace Papers.arxiv_2606_26065

local instance instSeparableL2FreqTC (d : ℕ) : SeparableSpace (L2Freq d) :=
  separableSpace_L2Freq d

/-! ### 2. Fixed-Block `L^p(Ω; C(Δ_T; 𝔏))` Cutoff Convergence (`\eqref{eq:fixed-block-conv}`) -/

private lemma norm_sub_coe_compact_of_eq {𝒞₀ ℰ₀ : Type*} [NormedAddCommGroup 𝒞₀]
    [InnerProductSpace ℝ 𝒞₀] [NormedAddCommGroup ℰ₀] [InnerProductSpace ℝ ℰ₀]
    {x a b : ↥(compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀)} (hx : x = a - b) :
    ‖x‖ = ‖(a : 𝒞₀ →L[ℝ] ℰ₀) - (b : 𝒞₀ →L[ℝ] ℰ₀)‖ := by
  subst hx; rfl

private lemma norm_sub_coe_compact_eq' {𝒞₀ ℰ₀ : Type*} [NormedAddCommGroup 𝒞₀]
    [InnerProductSpace ℝ 𝒞₀] [NormedAddCommGroup ℰ₀] [InnerProductSpace ℝ ℰ₀]
    {a b c d : ↥(compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀)} (hac : a = c) (hbd : b = d) :
    ‖a - b‖ = ‖(c : 𝒞₀ →L[ℝ] ℰ₀) - (d : 𝒞₀ →L[ℝ] ℰ₀)‖ := by
  subst hac hbd; rfl

private def cutoffDiffX {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {jN jQ jM : ℕ}
    (stL stTop : CutoffBlockState M jN jQ jM)
    (Z_op : ∀ {H : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)} (F : FourFlatteningSystem H),
      (∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) → Ω →
        ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))
    (u : ℝ × ℝ) (ω : Ω) :
    ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)) := by
  classical
  exact if hu : u ∈ TimeSimplex T then
    Z_op (statePullbackFlattening stL ⟨u, hu⟩) (state_schatten_ex stL ⟨u, hu⟩) ω -
      Z_op (statePullbackFlattening stTop ⟨u, hu⟩) (state_schatten_ex stTop ⟨u, hu⟩) ω
  else 0

private lemma cutoffDiffX_of_mem {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {jN jQ jM : ℕ}
    (stL stTop : CutoffBlockState M jN jQ jM)
    (Z_op : ∀ {H : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)} (F : FourFlatteningSystem H),
      (∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) → Ω →
        ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))
    {u : ℝ × ℝ} (hu : u ∈ TimeSimplex T) (ω : Ω) :
    cutoffDiffX M stL stTop Z_op u ω =
      Z_op (statePullbackFlattening stL ⟨u, hu⟩) (state_schatten_ex stL ⟨u, hu⟩) ω -
        Z_op (statePullbackFlattening stTop ⟨u, hu⟩) (state_schatten_ex stTop ⟨u, hu⟩) ω := by
  classical
  unfold cutoffDiffX; simp only [hu, ↓reduceDIte]

private lemma cutoffDiffX_memLp {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {p0 : ℝ} (hp0_ge2 : 2 ≤ p0) (hp0_hr1 : 1 ≤ p0)
    {jN jQ jM : ℕ} (stL stTop : CutoffBlockState M jN jQ jM)
    (Z_op : ∀ {H : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)} (F : FourFlatteningSystem H),
      (∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) → Ω →
        ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))
    (hZ_mem : ∀ {H : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)} (F : FourFlatteningSystem H)
      (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
      {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ (hr1 : 1 ≤ r),
      IsSchatten r hr1 F.f1 → IsSchatten r hr1 F.f2 →
      IsSchatten r hr1 F.f3 → IsSchatten r hr1 F.f4 →
      MemLp (Z_op F hSch) (ENNReal.ofReal q) P)
    {u : ℝ × ℝ} (hu : u ∈ TimeSimplex T) :
    MemLp (cutoffDiffX M stL stTop Z_op u) (ENNReal.ofReal p0) P := by
  have hSL := hasFourFlatteningSchatten_iff.mp
    (statePullbackFlattening_schatten stL ⟨u, hu⟩ hp0_ge2)
  have hST := hasFourFlatteningSchatten_iff.mp
    (statePullbackFlattening_schatten stTop ⟨u, hu⟩ hp0_ge2)
  have h1 := hZ_mem (statePullbackFlattening stL ⟨u, hu⟩) (state_schatten_ex stL ⟨u, hu⟩)
    hp0_ge2 le_rfl hp0_hr1 hSL.2.1 hSL.2.2.1 hSL.2.2.2.1 hSL.2.2.2.2
  have h2 := hZ_mem (statePullbackFlattening stTop ⟨u, hu⟩) (state_schatten_ex stTop ⟨u, hu⟩)
    hp0_ge2 le_rfl hp0_hr1 hST.2.1 hST.2.2.1 hST.2.2.2.1 hST.2.2.2.2
  exact (h1.sub h2).ae_eq
    (Eventually.of_forall fun ω ↦ (cutoffDiffX_of_mem M stL stTop Z_op hu ω).symm)

private lemma cutoffDiffX_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {p0 κ B0 : ℝ} (hp0_ge2 : 2 ≤ p0)
    (hp0_hr1 : 1 ≤ p0) (hκ : 0 < κ)
    {jN jQ jM : ℕ} (stL stTop : CutoffBlockState M jN jQ jM)
    (Z_op : ∀ {H : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)} (F : FourFlatteningSystem H),
      (∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) → Ω →
        ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))
    (hZ_sub : ∀ {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)}
      (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
      (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
      (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂)
      {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ (hr1 : 1 ≤ r),
      IsSchatten r hr1 (F₁.f1 - F₂.f1) → IsSchatten r hr1 (F₁.f2 - F₂.f2) →
      IsSchatten r hr1 (F₁.f3 - F₂.f3) → IsSchatten r hr1 (F₁.f4 - F₂.f4) →
      (eLpNorm (fun ω ↦ ‖(Z_op F₁ hSch₁ ω : L2Freq d →L[ℝ] L2Freq d) -
        (Z_op F₂ hSch₂ ω : L2Freq d →L[ℝ] L2Freq d)‖) (ENNReal.ofReal q) P).toReal ≤
        κ * r * gaugeSubSum hr1 F₁ F₂)
    (h_unif : ∀ u : ↥(TimeSimplex T),
      gaugeSubSum hp0_hr1 (statePullbackFlattening stL u) (statePullbackFlattening stTop u) ≤ B0)
    {u : ℝ × ℝ} (hu : u ∈ TimeSimplex T) :
    (eLpNorm (fun ω ↦ ‖cutoffDiffX M stL stTop Z_op u ω‖) (ENNReal.ofReal p0) P).toReal ≤
      κ * p0 * B0 := by
  have hp0_nn : 0 ≤ p0 := by linarith
  have hSL := hasFourFlatteningSchatten_iff.mp
    (statePullbackFlattening_schatten stL ⟨u, hu⟩ hp0_ge2)
  have hST := hasFourFlatteningSchatten_iff.mp
    (statePullbackFlattening_schatten stTop ⟨u, hu⟩ hp0_ge2)
  have hle := hZ_sub (statePullbackFlattening stL ⟨u, hu⟩)
    (statePullbackFlattening stTop ⟨u, hu⟩) (state_schatten_ex stL ⟨u, hu⟩)
    (state_schatten_ex stTop ⟨u, hu⟩) hp0_ge2 le_rfl hp0_hr1
    (Submodule.sub_mem _ hSL.2.1 hST.2.1) (Submodule.sub_mem _ hSL.2.2.1 hST.2.2.1)
    (Submodule.sub_mem _ hSL.2.2.2.1 hST.2.2.2.1) (Submodule.sub_mem _ hSL.2.2.2.2 hST.2.2.2.2)
  have heq : (fun ω ↦ ‖cutoffDiffX M stL stTop Z_op u ω‖) = fun ω ↦
      ‖(Z_op (statePullbackFlattening stL ⟨u, hu⟩) (state_schatten_ex stL ⟨u, hu⟩) ω :
          L2Freq d →L[ℝ] L2Freq d) -
        (Z_op (statePullbackFlattening stTop ⟨u, hu⟩) (state_schatten_ex stTop ⟨u, hu⟩) ω :
          L2Freq d →L[ℝ] L2Freq d)‖ :=
    funext fun ω ↦ norm_sub_coe_compact_of_eq (cutoffDiffX_of_mem M stL stTop Z_op hu ω)
  rw [heq]
  exact hle.trans (mul_le_mul_of_nonneg_left (h_unif ⟨u, hu⟩) (mul_nonneg hκ.le hp0_nn))

private lemma cutoffDiffX_inc {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {θ p0 κ B1 : ℝ} (hp0_ge2 : 2 ≤ p0)
    (hp0_hr1 : 1 ≤ p0) (hκ : 0 < κ)
    {jN jQ jM : ℕ} (stL stTop : CutoffBlockState M jN jQ jM)
    (Z_op : ∀ {H : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)} (F : FourFlatteningSystem H),
      (∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) → Ω →
        ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))
    (hZ_sub : ∀ {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)}
      (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
      (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
      (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂)
      {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ (hr1 : 1 ≤ r),
      IsSchatten r hr1 (F₁.f1 - F₂.f1) → IsSchatten r hr1 (F₁.f2 - F₂.f2) →
      IsSchatten r hr1 (F₁.f3 - F₂.f3) → IsSchatten r hr1 (F₁.f4 - F₂.f4) →
      (eLpNorm (fun ω ↦ ‖(Z_op F₁ hSch₁ ω : L2Freq d →L[ℝ] L2Freq d) -
        (Z_op F₂ hSch₂ ω : L2Freq d →L[ℝ] L2Freq d)‖) (ENNReal.ofReal q) P).toReal ≤
        κ * r * gaugeSubSum hr1 F₁ F₂)
    (hZ_sub_ae : ∀ {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)}
      (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
      (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
      (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂),
      Z_op (subFourFlattening F₁ F₂) (hasFourFlatteningSchatten_sub_exists hSch₁ hSch₂) =ᵐ[P]
        fun ω ↦ Z_op F₁ hSch₁ ω - Z_op F₂ hSch₂ ω)
    (h_hold : ∀ u v : ↥(TimeSimplex T),
      gaugeSubSum hp0_hr1
        (subFourFlattening (statePullbackFlattening stL u) (statePullbackFlattening stTop u))
        (subFourFlattening (statePullbackFlattening stL v) (statePullbackFlattening stTop v)) ≤
        B1 * (simplexDist u.1 v.1) ^ θ)
    {u v : ℝ × ℝ} (hu : u ∈ TimeSimplex T) (hv : v ∈ TimeSimplex T) :
    (eLpNorm (fun ω ↦ ‖cutoffDiffX M stL stTop Z_op u ω -
        cutoffDiffX M stL stTop Z_op v ω‖) (ENNReal.ofReal p0) P).toReal ≤
      κ * p0 * B1 * simplexDist u v ^ θ := by
  have hp0_nn : 0 ≤ p0 := by linarith
  have hSLu := hasFourFlatteningSchatten_iff.mp
    (statePullbackFlattening_schatten stL ⟨u, hu⟩ hp0_ge2)
  have hSTu := hasFourFlatteningSchatten_iff.mp
    (statePullbackFlattening_schatten stTop ⟨u, hu⟩ hp0_ge2)
  have hSLv := hasFourFlatteningSchatten_iff.mp
    (statePullbackFlattening_schatten stL ⟨v, hv⟩ hp0_ge2)
  have hSTv := hasFourFlatteningSchatten_iff.mp
    (statePullbackFlattening_schatten stTop ⟨v, hv⟩ hp0_ge2)
  have hSsub_u := isSchatten_subFourFlattening hSLu.2 hSTu.2
  have hSsub_v := isSchatten_subFourFlattening hSLv.2 hSTv.2
  have hSch_u := hasFourFlatteningSchatten_sub_exists
    (state_schatten_ex stL ⟨u, hu⟩) (state_schatten_ex stTop ⟨u, hu⟩)
  have hSch_v := hasFourFlatteningSchatten_sub_exists
    (state_schatten_ex stL ⟨v, hv⟩) (state_schatten_ex stTop ⟨v, hv⟩)
  have hle := hZ_sub
    (subFourFlattening (statePullbackFlattening stL ⟨u, hu⟩)
      (statePullbackFlattening stTop ⟨u, hu⟩))
    (subFourFlattening (statePullbackFlattening stL ⟨v, hv⟩)
      (statePullbackFlattening stTop ⟨v, hv⟩))
    hSch_u hSch_v hp0_ge2 le_rfl hp0_hr1
    (Submodule.sub_mem _ hSsub_u.1 hSsub_v.1) (Submodule.sub_mem _ hSsub_u.2.1 hSsub_v.2.1)
    (Submodule.sub_mem _ hSsub_u.2.2.1 hSsub_v.2.2.1)
    (Submodule.sub_mem _ hSsub_u.2.2.2 hSsub_v.2.2.2)
  have hae_u := hZ_sub_ae (statePullbackFlattening stL ⟨u, hu⟩)
    (statePullbackFlattening stTop ⟨u, hu⟩)
    (state_schatten_ex stL ⟨u, hu⟩) (state_schatten_ex stTop ⟨u, hu⟩)
  have hae_v := hZ_sub_ae (statePullbackFlattening stL ⟨v, hv⟩)
    (statePullbackFlattening stTop ⟨v, hv⟩)
    (state_schatten_ex stL ⟨v, hv⟩) (state_schatten_ex stTop ⟨v, hv⟩)
  have hae_norm : (fun ω ↦ ‖cutoffDiffX M stL stTop Z_op u ω -
        cutoffDiffX M stL stTop Z_op v ω‖) =ᵐ[P]
      fun ω ↦ ‖(Z_op (subFourFlattening (statePullbackFlattening stL ⟨u, hu⟩)
          (statePullbackFlattening stTop ⟨u, hu⟩)) hSch_u ω : L2Freq d →L[ℝ] L2Freq d) -
        (Z_op (subFourFlattening (statePullbackFlattening stL ⟨v, hv⟩)
          (statePullbackFlattening stTop ⟨v, hv⟩)) hSch_v ω : L2Freq d →L[ℝ] L2Freq d)‖ := by
    filter_upwards [hae_u, hae_v] with ω h1 h2
    exact norm_sub_coe_compact_eq'
      ((cutoffDiffX_of_mem M stL stTop Z_op hu ω).trans h1.symm)
      ((cutoffDiffX_of_mem M stL stTop Z_op hv ω).trans h2.symm)
  rw [eLpNorm_congr_ae hae_norm]
  exact hle.trans ((mul_le_mul_of_nonneg_left (h_hold ⟨u, hu⟩ ⟨v, hv⟩)
    (mul_nonneg hκ.le hp0_nn)).trans_eq (by ring))

private lemma cutoff_diff_eLpNorm_le_of_bounds {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂)
    {θ p p0 κ B0 B1 : ℝ} (hp : 2 ≤ p) (hp_le_p0 : p ≤ p0) (hp0_ge2 : 2 ≤ p0)
    (hθ_pos : 0 < θ) (hp0_gt : 4 / θ < p0) (hp0_hr1 : 1 ≤ p0)
    (hκ : 0 < κ) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    {jN jQ jM : ℕ} (stL stTop : CutoffBlockState M jN jQ jM)
    (Y_L Y_T : Ω → C(↥(TimeSimplex T),
      ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))))
    (Z_op : ∀ {H : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)} (F : FourFlatteningSystem H),
      (∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) → Ω →
        ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))
    (hYL_pt : ∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P,
      Y_L ω ⟨u, hu⟩ =
        Z_op (statePullbackFlattening stL ⟨u, hu⟩) (state_schatten_ex stL ⟨u, hu⟩) ω)
    (hYT_pt : ∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P,
      Y_T ω ⟨u, hu⟩ =
        Z_op (statePullbackFlattening stTop ⟨u, hu⟩) (state_schatten_ex stTop ⟨u, hu⟩) ω)
    (hZ_mem : ∀ {H : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)} (F : FourFlatteningSystem H)
      (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
      {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ (hr1 : 1 ≤ r),
      IsSchatten r hr1 F.f1 → IsSchatten r hr1 F.f2 →
      IsSchatten r hr1 F.f3 → IsSchatten r hr1 F.f4 →
      MemLp (Z_op F hSch) (ENNReal.ofReal q) P)
    (hZ_sub : ∀ {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)}
      (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
      (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
      (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂)
      {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ (hr1 : 1 ≤ r),
      IsSchatten r hr1 (F₁.f1 - F₂.f1) → IsSchatten r hr1 (F₁.f2 - F₂.f2) →
      IsSchatten r hr1 (F₁.f3 - F₂.f3) → IsSchatten r hr1 (F₁.f4 - F₂.f4) →
      (eLpNorm (fun ω ↦ ‖(Z_op F₁ hSch₁ ω : L2Freq d →L[ℝ] L2Freq d) -
        (Z_op F₂ hSch₂ ω : L2Freq d →L[ℝ] L2Freq d)‖) (ENNReal.ofReal q) P).toReal ≤
        κ * r * gaugeSubSum hr1 F₁ F₂)
    (hZ_sub_ae : ∀ {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)}
      (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
      (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
      (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂),
      Z_op (subFourFlattening F₁ F₂) (hasFourFlatteningSchatten_sub_exists hSch₁ hSch₂) =ᵐ[P]
        fun ω ↦ Z_op F₁ hSch₁ ω - Z_op F₂ hSch₂ ω)
    (h_unif : ∀ u : ↥(TimeSimplex T),
      gaugeSubSum hp0_hr1 (statePullbackFlattening stL u) (statePullbackFlattening stTop u) ≤ B0)
    (h_hold : ∀ u v : ↥(TimeSimplex T),
      gaugeSubSum hp0_hr1
        (subFourFlattening (statePullbackFlattening stL u) (statePullbackFlattening stTop u))
        (subFourFlattening (statePullbackFlattening stL v) (statePullbackFlattening stTop v)) ≤
        B1 * (simplexDist u.1 v.1) ^ θ) :
    (eLpNorm (fun ω ↦ ‖compactPathToOpPath (Y_L ω) - compactPathToOpPath (Y_T ω)‖)
      (ENNReal.ofReal p) P).toReal ≤
      timeChainingConst T p0 θ * (κ * p0 * B0 + κ * p0 * B1) := by
  have hp0_nn : 0 ≤ p0 := by linarith
  have hR0 : 0 ≤ κ * p0 * B0 := mul_nonneg (mul_nonneg hκ.le hp0_nn) hB0
  have hR1 : 0 ≤ κ * p0 * B1 := mul_nonneg (mul_nonneg hκ.le hp0_nn) hB1
  obtain ⟨Y_chain, _, hYc_pt, hYc_mem, hYc_bd⟩ := exists_chaining_on_submodule_full M.hT hp0_ge2
    hθ_pos hp0_gt hR0 hR1 (compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))
    isClosed_setOfPred_isCompactOperator
    (fun _ hu ↦ cutoffDiffX_memLp M hp0_ge2 hp0_hr1 stL stTop Z_op hZ_mem hu)
    (fun _ hu ↦ cutoffDiffX_bound M hp0_ge2 hp0_hr1 hκ stL stTop Z_op hZ_sub h_unif hu)
    (fun _ hu _ hv ↦
      cutoffDiffX_inc M hp0_ge2 hp0_hr1 hκ stL stTop Z_op hZ_sub hZ_sub_ae h_hold hu hv)
  have hYdiff_pt : ∀ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P,
      (Y_L ω - Y_T ω) ⟨u, hu⟩ = Y_chain ω ⟨u, hu⟩ := fun u hu ↦ by
    filter_upwards [hYL_pt u hu, hYT_pt u hu, hYc_pt u hu] with ω h1 h2 h3
    calc (Y_L ω - Y_T ω) ⟨u, hu⟩
        = Y_L ω ⟨u, hu⟩ - Y_T ω ⟨u, hu⟩ := ContinuousMap.sub_apply _ _ _
      _ = Z_op (statePullbackFlattening stL ⟨u, hu⟩) (state_schatten_ex stL ⟨u, hu⟩) ω -
            Z_op (statePullbackFlattening stTop ⟨u, hu⟩) (state_schatten_ex stTop ⟨u, hu⟩) ω :=
          congrArg₂ (· - ·) h1 h2
      _ = cutoffDiffX M stL stTop Z_op u ω := (cutoffDiffX_of_mem M stL stTop Z_op hu ω).symm
      _ = Y_chain ω ⟨u, hu⟩ := h3.symm
  have hYdiff_ae : (fun ω ↦ Y_L ω - Y_T ω) =ᵐ[P] Y_chain :=
    continuousModification_ae_eq_of_pointwise_ae M.hT hYdiff_pt
  have hnorm_ae : (fun ω ↦ ‖compactPathToOpPath (Y_L ω) - compactPathToOpPath (Y_T ω)‖) =ᵐ[P]
      fun ω ↦ ‖Y_chain ω‖ := by
    filter_upwards [hYdiff_ae] with ω hω
    rw [← compactPathToOpPath_sub (Y_L ω) (Y_T ω), hω, norm_compactPathToOpPath_eq]
  have _ := hYc_mem hp hp_le_p0
  rw [eLpNorm_congr_ae hnorm_ae]
  exact hYc_bd hp hp_le_p0

private lemma tendsto_cutoff_compactPath_of_chaos {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    {p : ℝ} (hp : 2 ≤ p) (κ : ℝ) (hκ : 0 < κ) (jN jQ jM : ℕ)
    (Y : GalerkinCutoff → Ω → C(↥(TimeSimplex T),
      ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))))
    (_hY_meas : ∀ Λ, AEStronglyMeasurable (Y Λ) P)
    (Z_op : ∀ {H : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)} (F : FourFlatteningSystem H),
      (∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) → Ω →
        ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))
    (hY_pt : ∀ Λ u (hu : u ∈ TimeSimplex T), ∀ᵐ ω ∂P,
      Y Λ ω ⟨u, hu⟩ =
        Z_op (statePullbackFlattening (stateOfModel M Λ jN jQ jM) ⟨u, hu⟩)
          (state_schatten_ex _ _) ω)
    (hZ_mem : ∀ {H : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)} (F : FourFlatteningSystem H)
      (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
      {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ (hr1 : 1 ≤ r),
      IsSchatten r hr1 F.f1 → IsSchatten r hr1 F.f2 →
      IsSchatten r hr1 F.f3 → IsSchatten r hr1 F.f4 →
      MemLp (Z_op F hSch) (ENNReal.ofReal q) P)
    (hZ_sub : ∀ {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)}
      (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
      (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
      (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂)
      {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ (hr1 : 1 ≤ r),
      IsSchatten r hr1 (F₁.f1 - F₂.f1) → IsSchatten r hr1 (F₁.f2 - F₂.f2) →
      IsSchatten r hr1 (F₁.f3 - F₂.f3) → IsSchatten r hr1 (F₁.f4 - F₂.f4) →
      (eLpNorm (fun ω ↦ ‖(Z_op F₁ hSch₁ ω : L2Freq d →L[ℝ] L2Freq d) -
        (Z_op F₂ hSch₂ ω : L2Freq d →L[ℝ] L2Freq d)‖) (ENNReal.ofReal q) P).toReal ≤
        κ * r * gaugeSubSum hr1 F₁ F₂)
    (hZ_sub_ae : ∀ {H₁ H₂ : FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d)}
      (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
      (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
      (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂),
      Z_op (subFourFlattening F₁ F₂) (hasFourFlatteningSchatten_sub_exists hSch₁ hSch₂) =ᵐ[P]
        fun ω ↦ Z_op F₁ hSch₁ ω - Z_op F₂ hSch₂ ω) :
    Tendsto (fun jL : ℕ ↦
      (eLpNorm (fun ω ↦ ‖compactPathToOpPath (Y (jL : GalerkinCutoff) ω) -
        compactPathToOpPath (Y ⊤ ω)‖) (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) := by
  let θ : ℝ := min ass.theta0 1
  have hθ_pos : 0 < θ := lt_min ass.htheta0_pos zero_lt_one
  have hθ_le : θ ≤ ass.theta0 := min_le_left _ _
  let p0 : ℝ := max p (4 / θ + 1)
  have hp_le_p0 : p ≤ p0 := le_max_left _ _
  have hp0_ge2 : 2 ≤ p0 := hp.trans hp_le_p0
  have hp0_gt : 4 / θ < p0 := (lt_add_one (4 / θ)).trans_le (le_max_right _ _)
  have hp0_hr1 : 1 ≤ p0 := one_le_two.trans hp0_ge2
  obtain ⟨A0, A1, hA0, hA1, htri⟩ := pullback_triple_bounds M ass jN jQ jM hθ_pos hθ_le hp0_ge2
  let K_tot : ℝ := timeChainingConst T p0 θ * (κ * p0) * (A0 + A1) + 1
  have hK_pos : 0 < K_tot := by
    have := timeChainingConst_nonneg T p0 θ
    have : 0 ≤ p0 := by linarith
    dsimp only [K_tot]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δin : ℝ := ε / (2 * K_tot)
  have hδin : 0 < δin := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (@htri δin hδin)
  refine ⟨N, fun jL hjL ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hbd := cutoff_diff_eLpNorm_le_of_bounds M hp hp_le_p0 hp0_ge2 hθ_pos hp0_gt hp0_hr1
    hκ (mul_nonneg hA0 hδin.le) (mul_nonneg hA1 hδin.le)
    (stateOfModel M (jL : GalerkinCutoff) jN jQ jM) (stateOfModel M ⊤ jN jQ jM)
    (Y (jL : GalerkinCutoff)) (Y ⊤) Z_op (hY_pt (jL : GalerkinCutoff)) (hY_pt ⊤)
    hZ_mem hZ_sub hZ_sub_ae (hN jL hjL).1 fun u v ↦
      ((hN jL hjL).2 u v).trans_eq (by ring)
  refine hbd.trans_lt ?_
  calc timeChainingConst T p0 θ * (κ * p0 * (A0 * δin) + κ * p0 * (A1 * δin))
      = (timeChainingConst T p0 θ * (κ * p0) * (A0 + A1)) * δin := by ring
    _ ≤ K_tot * δin := mul_le_mul_of_nonneg_right (by dsimp only [K_tot]; linarith) hδin.le
    _ = ε / 2 := by dsimp only [δin]; field_simp [hK_pos.ne']
    _ < ε := half_lt_self hε

/-- Theorem `thm:block` (`\eqref{eq:fixed-block-conv}`, decoupled case): for every fixed dyadic
triple `(jN, jQ, jM)` and `2 ≤ p`, `decoupledBlockPath ... (jL : GalerkinCutoff)` converges to
`decoupledBlockPath ... ⊤` in `L^p(Ω; C(Δ_T; 𝔏(L²_q, L²_n)))` as `jL → ∞`, independently of
`GalerkinFiniteStateCondition`. -/
theorem tendsto_decoupledBlockPath_cutoff {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    {p : ℝ} (hp : 2 ≤ p)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) :
    Tendsto (fun jL : ℕ ↦
      (eLpNorm (fun ω ↦ ‖decoupledBlockPath hW1 hW2 hindep M ass (jL : GalerkinCutoff) jN jQ jM ω -
        decoupledBlockPath hW1 hW2 hindep M ass ⊤ jN jQ jM ω‖)
        (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) := by
  have _ := hW1.isProbabilityMeasure
  simp only [decoupledBlockPath_eq_compact]
  refine tendsto_cutoff_compactPath_of_chaos M ass hp 8 (by norm_num) jN jQ jM
    (fun Λ ↦ decoupledBlockCompactPath hW1 hW2 hindep M ass Λ jN jQ jM)
    (fun Λ ↦ aestronglyMeasurable_decoupledBlockCompactPath hW1 hW2 hindep M ass Λ jN jQ jM)
    (fun {_} F hSch ↦ decoupledChaosOperator hW1 hW2 hindep F hSch)
    (fun Λ u hu ↦ by
      filter_upwards [decoupledBlockCompactPath_ae_eq hW1 hW2 hindep M ass Λ jN jQ jM
        ⟨u, hu⟩] with ω hω
      exact hω.trans (stateDecoupledX_of_mem hW1 hW2 hindep _ hu ω))
    (fun {_} F hSch {_ _} hq hqr hr1 h1 h2 h3 h4 ↦
      memLp_decoupledChaosOperator hW1 hW2 hindep F hSch hq hqr hr1 h1 h2 h3 h4)
    (fun {_ _} F₁ F₂ hSch₁ hSch₂ {_ _} hq hqr hr1 h1 h2 h3 h4 ↦ by
      simpa only [← gaugeSubSum_def] using
        eLpNorm_opNorm_decoupledChaos_sub_le hW1 hW2 hindep F₁ F₂ hSch₁ hSch₂ hq hqr hr1
          h1 h2 h3 h4)
    (fun {_ _} F₁ F₂ hSch₁ hSch₂ ↦
      decoupledChaosOperator_sub_ae hW1 hW2 hindep F₁ F₂ hSch₁ hSch₂)

/-- Theorem `thm:block` (`\eqref{eq:fixed-block-conv}`, Wick-centered case): for every fixed dyadic
triple `(jN, jQ, jM)` and `2 ≤ p`, `wickBlockPath ... (jL : GalerkinCutoff)` converges to
`wickBlockPath ... ⊤` in `L^p(Ω; C(Δ_T; 𝔏(L²_q, L²_n)))` as `jL → ∞`, independently of
`GalerkinFiniteStateCondition`. -/
theorem tendsto_wickBlockPath_cutoff {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    {p : ℝ} (hp : 2 ≤ p)
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (jN jQ jM : ℕ) :
    Tendsto (fun jL : ℕ ↦
      (eLpNorm (fun ω ↦ ‖wickBlockPath hW M ass (jL : GalerkinCutoff) jN jQ jM ω -
        wickBlockPath hW M ass ⊤ jN jQ jM ω‖)
        (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) := by
  have _ := hW.isProbabilityMeasure
  simp only [wickBlockPath_eq_compact]
  refine tendsto_cutoff_compactPath_of_chaos M ass hp 16 (by norm_num) jN jQ jM
    (fun Λ ↦ wickBlockCompactPath hW M ass Λ jN jQ jM)
    (fun Λ ↦ aestronglyMeasurable_wickBlockCompactPath hW M ass Λ jN jQ jM)
    (fun {_} F hSch ↦ wickChaosOperator hW F hSch)
    (fun Λ u hu ↦ by
      filter_upwards [wickBlockCompactPath_ae_eq hW M ass Λ jN jQ jM ⟨u, hu⟩] with ω hω
      exact hω.trans (stateWickX_of_mem hW _ hu ω))
    (fun {_} F hSch {_ _} hq hqr hr1 h1 h2 h3 h4 ↦
      memLp_wickChaosOperator hW F hSch hq hqr hr1 h1 h2 h3 h4)
    (fun {_ _} F₁ F₂ hSch₁ hSch₂ {_ _} hq hqr hr1 h1 h2 h3 h4 ↦ by
      simpa only [← gaugeSubSum_def] using
        eLpNorm_opNorm_wickChaos_sub_le hW F₁ F₂ hSch₁ hSch₂ hq hqr hr1 h1 h2 h3 h4)
    (fun {_ _} F₁ F₂ hSch₁ hSch₂ ↦ wickChaosOperator_sub_ae hW F₁ F₂ hSch₁ hSch₂)

end Papers.arxiv_2606_26065
