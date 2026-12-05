module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2610_21231.ThetaFunctional

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Theorem 1: Differential Sufficient Condition for Subadditive Mutual $f$-Information

This module bridges concavity of $\Theta_{p, W}$ (from `ThetaFunctional`) via support
restriction and channel perturbation to `IsSubadditiveFGenerator` and proves Theorem 1
(`mutualFInfo_subadditive_of_diff_cond`) for *On the Subadditivity of Mutual $f$-Information*
(`arXiv:2610.21231v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21231.isSubadditiveFGenerator_of_concaveOn_thetaFunctional`:
  bridge from concavity of $\Theta_{p_X, W}$ to `IsSubadditiveFGenerator`.
* `Papers.arxiv_2610_21231.isSubadditiveFGenerator_of_diff_cond_Ioi`:
  fourth-order differential sufficient condition on `(0, ∞)`.
* `Papers.arxiv_2610_21231.mutualFInfo_subadditive_of_diff_cond`:
  Theorem 1.

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  `\label{thm:mutual-f-subadditivity}` and `\label{app:mutual-f-subadditivity}`.

## Formalization Notes

None.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

/-! ### Theorem 1 bridge from concavity of $\Theta_{p, W}$ to `IsSubadditiveFGenerator` -/

section Theorem1Bridge

private lemma fDiv_map_injective {A B : Type*} [Finite A]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {e : A → B} (he : Function.Injective e)
    (μ ν : Measure A) [IsFiniteMeasure ν] :
    InformationTheory.fDiv f (μ.map e) (ν.map e) = InformationTheory.fDiv f μ ν := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hm : Measurable e := measurable_of_finite e
  by_cases hμν : μ ≪ ν
  · refine (InformationTheory.fDiv_eq_of_rnDeriv_comp_ae hf (hμν.map hm) hμν hm rfl ?_).symm
    rw [EventuallyEq, ae_iff, ← (Set.toFinite {a : A | ¬μ.rnDeriv ν a =
        ((μ.map e).rnDeriv (ν.map e) ∘ e) a}).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    by_contra hνa
    have hpre : e ⁻¹' {e a} = {a} := by ext x; simp [he.eq_iff]
    have hνea : (ν.map e) {e a} ≠ 0 := by
      rwa [Measure.map_apply hm (measurableSet_singleton (e a)), hpre]
    apply (Set.toFinite _).mem_toFinset.mp ha
    simp only [Function.comp_apply]
    rw [Measure.rnDeriv_eq_measure_singleton_div hνa (measure_ne_top ν _),
      Measure.rnDeriv_eq_measure_singleton_div hνea (measure_ne_top (ν.map e) _),
      Measure.map_apply hm (measurableSet_singleton (e a)),
      Measure.map_apply hm (measurableSet_singleton (e a)), hpre]
  · have hnot : ¬ μ.map e ≪ ν.map e := fun hmap ↦ hμν <| Measure.AbsolutelyContinuous.mk
      fun s _ hs ↦ by
        have hes : MeasurableSet (e '' s) := (Set.toFinite (e '' s)).measurableSet
        have hμe := hmap (by rwa [Measure.map_apply hm hes, he.preimage_image])
        rwa [Measure.map_apply hm hes, he.preimage_image] at hμe
    rw [InformationTheory.fDiv_of_not_ac f hμν, InformationTheory.fDiv_of_not_ac f hnot]

private lemma fDivIntegrand_zero_eq_top_of_fDivAtZero {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hat0 : InformationTheory.fDivAtZero f = ⊤) :
    InformationTheory.fDivIntegrand f 0 = ⊤ := by
  by_contra hne
  set a : ℝ := InformationTheory.fDivSubgrad f
  set M : ℝ := (InformationTheory.fDivIntegrand f 0).toReal + |a| + 1
  have htend : Tendsto (fun t : ℝ ↦ (f t : EReal)) (𝓝[>] 0) (𝓝 ⊤) := by
    simpa [hat0] using InformationTheory.tendsto_fDivAtZero hf
  have hmem1 : {t : ℝ | (M : EReal) < (f t : EReal)} ∈ 𝓝[>] (0 : ℝ) :=
    htend (Ioi_mem_nhds (EReal.coe_lt_top M))
  have hmem2 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  obtain ⟨s, hs_gt, hs_oo⟩ := Filter.nonempty_of_mem (inter_mem hmem1 hmem2)
  have hM_lt : M < f s := EReal.coe_lt_coe_iff.mp hs_gt
  have ha_bound : a * (s - 1) ≤ |a| := (le_abs_self _).trans <| (abs_mul a (s - 1)).symm ▸
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hs_oo.1], by linarith [hs_oo.2]⟩)
      (abs_nonneg a)).trans_eq (mul_one _)
  have hlt_real : (InformationTheory.fDivIntegrand f 0).toReal < f s - a * (s - 1) := by
    dsimp [M] at hM_lt; linarith
  have hle_sup : ENNReal.ofReal (f s - a * (s - 1)) ≤ InformationTheory.fDivIntegrand f 0 := by
    rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivShifted_of_nonpos _ _ le_rfl]
    exact le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (f u.1 - a * (u.1 - 1))) ⟨s, hs_oo⟩
  have hlt_enn : InformationTheory.fDivIntegrand f 0 < ENNReal.ofReal (f s - a * (s - 1)) := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt_real)).mpr
      hlt_real
  exact absurd (hlt_enn.trans_le hle_sup) (lt_irrefl _)

private lemma measure_sum_restrict_support {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : Measure Ω) (W : Ω → ι) (hW : Measurable W) {A : Set Ω} (hA : MeasurableSet A) :
    ∑ w : {w : ι // P (W ⁻¹' {w}) ≠ 0}, P (A ∩ W ⁻¹' {w.1}) = P A := by
  classical
  let S : Finset ι := Finset.univ.filter fun w : ι ↦ P (W ⁻¹' {w}) ≠ 0
  have heq1 : ∑ w : {w : ι // P (W ⁻¹' {w}) ≠ 0}, P (A ∩ W ⁻¹' {w.1}) =
      ∑ w ∈ S, P (A ∩ W ⁻¹' {w}) :=
    (Finset.sum_subtype S (fun _ ↦ by simp [S]) (fun w ↦ P (A ∩ W ⁻¹' {w}))).symm
  have heq2 : ∑ w ∈ S, P (A ∩ W ⁻¹' {w}) = ∑ w : ι, P (A ∩ W ⁻¹' {w}) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hw
    exact measure_mono_null Set.inter_subset_right hw
  rw [heq1, heq2, ← measure_biUnion_finset
    (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ (h₁ : _ ∈ A ∩ W ⁻¹' {_})
      (h₂ : _ ∈ A ∩ W ⁻¹' {_}) ↦ hne (h₁.2.symm.trans h₂.2))
    (fun w _ ↦ hA.inter (hW (measurableSet_singleton w)))]
  congr 1; ext ω; simp

private lemma thetaFunctional_markov_ineq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : ℝ → ℝ) (hf1 : f 1 = 0)
    (p : α → ℝ) (hp_pos : ∀ x, 0 < p x) (hp_sum : ∑ x, p x = 1)
    (WY : α → β → ℝ) (hWY_pos : ∀ x y, 0 < WY x y)
    (WZ : α → γ → ℝ) (hWZ_pos : ∀ x z, 0 < WZ x z) (hWZ_sum : ∀ x, ∑ z, WZ x z = 1)
    (hconc : ConcaveOn ℝ {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1}
      (thetaFunctional f p WY)) :
    ∑ x : α, ∑ y : β, ∑ z : γ, (p x * (∑ x', p x' * WY x' y * WZ x' z)) *
        f ((p x * WY x y * WZ x z) / (p x * (∑ x', p x' * WY x' y * WZ x' z))) ≤
      (∑ x : α, ∑ y : β, (p x * (∑ x', p x' * WY x' y)) *
          f ((p x * WY x y) / (p x * (∑ x', p x' * WY x' y)))) +
        (∑ x : α, ∑ z : γ, (p x * (∑ x', p x' * WZ x' z)) *
          f ((p x * WZ x z) / (p x * (∑ x', p x' * WZ x' z)))) := by
  have hne : Nonempty α := by by_contra! hemp; simp [Finset.univ_eq_empty] at hp_sum
  obtain ⟨x₀⟩ := hne
  let pY : β → ℝ := fun y ↦ ∑ x, p x * WY x y
  let pZ : γ → ℝ := fun z ↦ ∑ x, p x * WZ x z
  let pYZ : β → γ → ℝ := fun y z ↦ ∑ x, p x * WY x y * WZ x z
  have hpY_pos : ∀ y, 0 < pY y := fun y ↦ lt_of_lt_of_le (mul_pos (hp_pos x₀) (hWY_pos x₀ y))
    (Finset.single_le_sum (fun x _ ↦ (mul_pos (hp_pos x) (hWY_pos x y)).le) (Finset.mem_univ x₀))
  have hpZ_pos : ∀ z, 0 < pZ z := fun z ↦ lt_of_lt_of_le (mul_pos (hp_pos x₀) (hWZ_pos x₀ z))
    (Finset.single_le_sum (fun x _ ↦ (mul_pos (hp_pos x) (hWZ_pos x z)).le) (Finset.mem_univ x₀))
  have hpYZ_pos : ∀ y z, 0 < pYZ y z := fun y z ↦
    lt_of_lt_of_le (mul_pos (mul_pos (hp_pos x₀) (hWY_pos x₀ y)) (hWZ_pos x₀ z))
      (Finset.single_le_sum (fun x _ ↦ (mul_pos (mul_pos (hp_pos x) (hWY_pos x y))
        (hWZ_pos x z)).le) (Finset.mem_univ x₀))
  have hpZ_sum : ∑ z, pZ z = 1 := by
    dsimp only [pZ]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hWZ_sum, mul_one, hp_sum]
  let rZ : γ → α → ℝ := fun z x ↦ p x * WZ x z / pZ z
  have hrZ_mem : ∀ z, rZ z ∈ {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1} := fun z ↦
    ⟨fun x ↦ div_pos (mul_pos (hp_pos x) (hWZ_pos x z)) (hpZ_pos z),
      by dsimp only [rZ]; rw [← Finset.sum_div, div_self (hpZ_pos z).ne']⟩
  have hbary : (∑ z : γ, pZ z • rZ z) = p := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rZ]
    simp_rw [fun z : γ ↦ mul_div_cancel₀ (p x * WZ x z) (hpZ_pos z).ne', ← Finset.mul_sum,
      hWZ_sum x, mul_one]
  have hjensen := hconc.le_map_sum (t := Finset.univ) (w := pZ) (p := rZ)
    (fun z _ ↦ (hpZ_pos z).le) hpZ_sum (fun z _ ↦ hrZ_mem z)
  simp only [smul_eq_mul, hbary] at hjensen
  have hRHS_eq : thetaFunctional f p WY p =
      ∑ x : α, ∑ y : β, (p x * pY y) * f ((p x * WY x y) / (p x * pY y)) := by
    have h0 : ∑ x : α, p x * f (p x / p x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [div_self (hp_pos x).ne', hf1, mul_zero]
    rw [thetaFunctional_apply, h0, sub_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [pY]; rw [div_div, mul_comm (∑ x', p x' * WY x' y) (p x), mul_assoc,
      mul_left_comm (∑ x', p x' * WY x' y) (p x)]
  have hLHS_eq : (∑ z : γ, pZ z * thetaFunctional f p WY (rZ z)) =
      (∑ x : α, ∑ y : β, ∑ z : γ,
        (p x * pYZ y z) * f ((p x * WY x y * WZ x z) / (p x * pYZ y z))) -
      (∑ x : α, ∑ z : γ, (p x * pZ z) * f ((p x * WZ x z) / (p x * pZ z))) := by
    have hterm_z : ∀ z : γ, pZ z * thetaFunctional f p WY (rZ z) =
        (∑ y : β, ∑ x : α, (p x * pYZ y z) * f ((p x * WY x y * WZ x z) / (p x * pYZ y z))) -
        (∑ x : α, (p x * pZ z) * f ((p x * WZ x z) / (p x * pZ z))) := fun z ↦ by
      rw [thetaFunctional_apply, mul_sub]; congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hsum_ry : ∑ x : α, rZ z x * WY x y = pYZ y z / pZ z := by
          simp_rw [show ∀ x : α, rZ z x * WY x y = (p x * WY x y * WZ x z) / pZ z from
            fun x ↦ by dsimp [rZ]; ring, ← Finset.sum_div]; rfl
        rw [hsum_ry, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← mul_assoc, show (rZ z x * WY x y / (pYZ y z / pZ z)) / p x =
            (p x * WY x y * WZ x z) / (p x * pYZ y z) from by
              dsimp [rZ]; field_simp [(hp_pos x).ne', (hpZ_pos z).ne', (hpYZ_pos y z).ne'],
          ← mul_assoc, show pZ z * (pYZ y z / pZ z) * p x = p x * pYZ y z from by
            field_simp [(hpZ_pos z).ne']]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← mul_assoc, mul_comm (pZ z) (p x), show rZ z x / p x = (p x * WZ x z) / (p x * pZ z)
          from by dsimp [rZ]; field_simp [(hp_pos x).ne', (hpZ_pos z).ne']]
    simp_rw [hterm_z, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·)
      (Finset.sum_comm.trans <| (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
        Finset.sum_comm) Finset.sum_comm
  rw [hRHS_eq, hLHS_eq] at hjensen; linarith

private lemma fDiv_eq_fDiv_if_zero {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf1 : f 1 = 0) (f₀ : ℝ) (μ ν : Measure α) :
    InformationTheory.fDiv f μ ν =
      InformationTheory.fDiv (fun t ↦ if t = 0 then f₀ else f t) μ ν := by
  let fExt : ℝ → ℝ := fun t ↦ if t = 0 then f₀ else f t
  by_cases hμν : μ ≪ ν
  · rw [InformationTheory.fDiv_of_ac f hμν, InformationTheory.fDiv_of_ac fExt hμν]
    have hsub_eq : InformationTheory.fDivSubgrad f = InformationTheory.fDivSubgrad fExt := by
      rw [InformationTheory.fDivSubgrad_def, InformationTheory.fDivSubgrad_def]; congr 1
      exact Set.image_congr fun t ht ↦ by simp [fExt, ne_of_gt ht.1, hf1]
    refine lintegral_congr fun x ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := (μ.rnDeriv ν x))) with hr0 | hr_pos
    · rw [← hr0, InformationTheory.fDivIntegrand_def, InformationTheory.fDivIntegrand_def,
        InformationTheory.fDivShifted_of_nonpos _ _ le_rfl,
        InformationTheory.fDivShifted_of_nonpos _ _ le_rfl, hsub_eq]
      exact iSup_congr fun s ↦ by simp [fExt, ne_of_gt s.2.1]
    · rw [InformationTheory.fDivIntegrand_def, InformationTheory.fDivIntegrand_def,
        InformationTheory.fDivShifted_of_pos _ _ hr_pos,
        InformationTheory.fDivShifted_of_pos _ _ hr_pos, hsub_eq]
      simp [fExt, ne_of_gt hr_pos]
  · rw [InformationTheory.fDiv_of_not_ac f hμν, InformationTheory.fDiv_of_not_ac fExt hμν]

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {l : Filter α}
    {F : ι → α → ℝ} {L : ι → ℝ} (hF : ∀ i ∈ s, Tendsto (F i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, F i x) l (𝓝 (∑ i ∈ s, L i)) :=
  tendsto_finsetSum s hF

private lemma tendsto_persp_pos {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    {px : ℝ} (hpx : 0 < px) {wε qε : ℝ → ℝ} {w₀ q₀ : ℝ}
    (hw_tend : Tendsto wε (𝓝[>] 0) (𝓝 w₀)) (hq_tend : Tendsto qε (𝓝[>] 0) (𝓝 q₀))
    (hw₀ : 0 ≤ w₀) (hq₀ : 0 < q₀) (hw_ev : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 < wε ε)
    (hq_ev : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 < qε ε) :
    Tendsto (fun ε ↦ (px * qε ε) * f ((px * wε ε) / (px * qε ε)))
      (𝓝[>] 0) (𝓝 ((px * q₀) * f ((px * w₀) / (px * q₀)))) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hden_pos : 0 < px * q₀ := mul_pos hpx hq₀
  have hrat_tend : Tendsto (fun ε ↦ (px * wε ε) / (px * qε ε))
      (𝓝[>] 0) (𝓝 ((px * w₀) / (px * q₀))) :=
    (tendsto_const_nhds.mul hw_tend).div (tendsto_const_nhds.mul hq_tend) hden_pos.ne'
  have hrat_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (px * wε ε) / (px * qε ε) ∈ Set.Ici (0 : ℝ) := by
    filter_upwards [hIoo] with ε hε
    exact (div_pos (mul_pos hpx (hw_ev ε hε)) (mul_pos hpx (hq_ev ε hε))).le
  exact (tendsto_const_nhds.mul hq_tend).mul ((hf_cont _ (div_nonneg (mul_nonneg hpx.le hw₀)
    hden_pos.le)).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hrat_tend hrat_ev))

private lemma mutualFInfoRV_eq_fDiv_support {Ω σ σ' τ τ' : Type*} [MeasurableSpace Ω]
    [Finite σ] [Finite τ] [Finite σ'] [Finite τ'] [MeasurableSpace σ] [MeasurableSpace τ]
    [MeasurableSpace σ'] [MeasurableSpace τ'] [MeasurableSingletonClass σ]
    [MeasurableSingletonClass τ] [MeasurableSingletonClass σ'] [MeasurableSingletonClass τ']
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → σ} {V : Ω → τ}
    (hU : Measurable U) (hV : Measurable V)
    {e₁ : σ' → σ} {e₂ : τ' → τ} (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (pU : PMF σ') (pV : PMF τ') (pUV : PMF (σ' × τ'))
    (hpU : ∀ a : σ', pU a = P (U ⁻¹' {e₁ a})) (hpV : ∀ b : τ', pV b = P (V ⁻¹' {e₂ b}))
    (hpUV : ∀ ab : σ' × τ', pUV ab = P (U ⁻¹' {e₁ ab.1} ∩ V ⁻¹' {e₂ ab.2}))
    (hU0 : ∀ x : σ, P (U ⁻¹' {x}) ≠ 0 → x ∈ Set.range e₁)
    (hV0 : ∀ y : τ, P (V ⁻¹' {y}) ≠ 0 → y ∈ Set.range e₂) :
    mutualFInfoRV f U V P = InformationTheory.fDiv f pUV.toMeasure (pU.prod pV).toMeasure := by
  let e : σ' × τ' → σ × τ := Prod.map e₁ e₂
  have he : Function.Injective e := he₁.prodMap he₂
  have hm : Measurable e := measurable_of_finite e
  have hUVm : Measurable (fun ω ↦ (U ω, V ω)) := hU.prodMk hV
  have hpre : ∀ a b, e ⁻¹' {(e₁ a, e₂ b)} = {(a, b)} := fun a b ↦ by
    ext ⟨a', b'⟩; simp [e, he₁.eq_iff, he₂.eq_iff]
  have hemp₁ : ∀ x y, (¬∃ a, e₁ a = x) → e ⁻¹' {(x, y)} = ∅ := fun x y hx ↦ by
    ext ⟨a', b'⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, e, Prod.map_apply,
      Prod.mk.injEq, Set.mem_empty_iff_false, iff_false, not_and]; exact fun h _ ↦ hx ⟨a', h⟩
  have hemp₂ : ∀ x y, (¬∃ b, e₂ b = y) → e ⁻¹' {(x, y)} = ∅ := fun x y hy ↦ by
    ext ⟨a', b'⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, e, Prod.map_apply,
      Prod.mk.injEq, Set.mem_empty_iff_false, iff_false, not_and]; exact fun _ h ↦ hy ⟨b', h⟩
  have hmap_UV : pUV.toMeasure.map e = P.map (fun ω ↦ (U ω, V ω)) := by
    refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
    rw [Measure.map_apply hm (measurableSet_singleton _),
      Measure.map_apply hUVm (measurableSet_singleton _),
      show (fun ω ↦ (U ω, V ω)) ⁻¹' {(x, y)} = U ⁻¹' {x} ∩ V ⁻¹' {y} by ext ω; simp]
    by_cases hx : ∃ a, e₁ a = x
    · obtain ⟨a, rfl⟩ := hx; by_cases hy : ∃ b, e₂ b = y
      · obtain ⟨b, rfl⟩ := hy
        rw [hpre a b, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hpUV]
      · simp [hemp₂ _ _ hy, measure_mono_null Set.inter_subset_right
          (by by_contra hne; exact hy (hV0 y hne))]
    · simp [hemp₁ _ _ hx, measure_mono_null Set.inter_subset_left
        (by by_contra hne; exact hx (hU0 x hne))]
  have hmap_prod : (pU.prod pV).toMeasure.map e =
      (P.map (fun ω ↦ (U ω, V ω))).fst.prod (P.map (fun ω ↦ (U ω, V ω))).snd := by
    rw [show (P.map (fun ω ↦ (U ω, V ω))).fst = P.map U from
        by rw [Measure.fst, Measure.map_map measurable_fst hUVm]; rfl,
      show (P.map (fun ω ↦ (U ω, V ω))).snd = P.map V from
        by rw [Measure.snd, Measure.map_map measurable_snd hUVm]; rfl]
    refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
    rw [Measure.map_apply hm (measurableSet_singleton _), ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.map_apply hU (measurableSet_singleton _),
      Measure.map_apply hV (measurableSet_singleton _)]
    by_cases hx : ∃ a, e₁ a = x
    · obtain ⟨a, rfl⟩ := hx; by_cases hy : ∃ b, e₂ b = y
      · obtain ⟨b, rfl⟩ := hy
        rw [Set.singleton_prod_singleton, hpre a b,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply, hpU, hpV]
      · simp [Set.singleton_prod_singleton, hemp₂ _ _ hy,
          show P (V ⁻¹' {y}) = 0 by by_contra hne; exact hy (hV0 y hne)]
    · simp [Set.singleton_prod_singleton, hemp₁ _ _ hx,
        show P (U ⁻¹' {x}) = 0 by by_contra hne; exact hx (hU0 x hne)]
  rw [mutualFInfoRV_def, mutualFInfo_def, ← hmap_prod, ← hmap_UV]
  exact fDiv_map_injective hf he pUV.toMeasure (pU.prod pV).toMeasure

private lemma sum_toReal_eq {ι : Type*} [Fintype ι] {g : ι → ℝ≥0∞} {a : ℝ≥0∞}
    (hg : ∀ i, g i ≠ ⊤) (h : ∑ i, g i = a) : ∑ i, (g i).toReal = a.toReal := by
  have h' := congrArg ENNReal.toReal h; rwa [ENNReal.toReal_sum fun i _ ↦ hg i] at h'

private lemma sum_prod_fDiv_pos {A B : Type*} [Fintype A] [Fintype B] (f : ℝ → ℝ)
    (pA : PMF A) (pB : PMF B) (pAB : PMF (A × B)) (hpA : ∀ a, pA a ≠ 0) (hpB : ∀ b, pB b ≠ 0)
    (W : A → B → ℝ) (hW : ∀ a b, (pAB (a, b)).toReal = (pA a).toReal * W a b) :
    (∑ ab : A × B, if (pA.prod pB) ab = 0 then 0 else
        ((pA.prod pB) ab).toReal * f ((pAB ab).toReal / ((pA.prod pB) ab).toReal)) =
      ∑ a : A, ∑ b : B, ((pA a).toReal * (pB b).toReal) *
        f (((pA a).toReal * W a b) / ((pA a).toReal * (pB b).toReal)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hnz : (pA.prod pB) (a, b) ≠ 0 := by simp [PMF.prod_apply, hpA a, hpB b]
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hnz, PMF.prod_apply, ENNReal.toReal_mul, hW a b]

private lemma tendsto_sum_persp_channel {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) {p : A → ℝ} (hp_pos : ∀ a, 0 < p a)
    {W : A → B → ℝ} (hW_nn : ∀ a b, 0 ≤ W a b) (hW_sum : ∀ a, ∑ b, W a b = 1)
    {pB : B → ℝ} (hpB_pos : ∀ b, 0 < pB b) (hpB_eq : ∀ b, ∑ a, p a * W a b = pB b) :
    let Wε : ℝ → A → B → ℝ := fun ε a b ↦ (1 - ε) * W a b + ε / Fintype.card B
    let pBε : ℝ → B → ℝ := fun ε b ↦ ∑ a, p a * Wε ε a b
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ a b, 0 < Wε ε a b) ∧ (∀ ε a, ∑ b, Wε ε a b = 1) ∧
      (∀ a b, Tendsto (fun ε ↦ Wε ε a b) (𝓝[>] 0) (𝓝 (W a b))) ∧
      (∀ b, Tendsto (fun ε ↦ pBε ε b) (𝓝[>] 0) (𝓝 (pB b))) ∧
      Tendsto (fun ε ↦ ∑ a : A, ∑ b : B,
          (p a * pBε ε b) * f ((p a * Wε ε a b) / (p a * pBε ε b)))
        (𝓝[>] 0) (𝓝 (∑ a : A, ∑ b : B, (p a * pB b) * f ((p a * W a b) / (p a * pB b)))) := by
  intro Wε pBε
  have hbCard : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hWε_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ a b, 0 < Wε ε a b := fun ε hε a b ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε.2.le) (hW_nn a b))
      (div_pos hε.1 hbCard)
  have hWε_sum : ∀ ε a, ∑ b : B, Wε ε a b = 1 := fun ε a ↦ by
    simp only [Wε, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [hW_sum a, mul_one, mul_div_cancel₀ _ hbCard.ne', sub_add_cancel]
  have htW : ∀ a b, Tendsto (fun ε ↦ Wε ε a b) (𝓝[>] 0) (𝓝 (W a b)) := fun a b ↦ by
    have hc : Continuous (fun ε : ℝ ↦ (1 - ε) * W a b + ε / Fintype.card B) := by fun_prop
    simpa [Wε] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have htpB : ∀ b, Tendsto (fun ε ↦ pBε ε b) (𝓝[>] 0) (𝓝 (pB b)) := fun b ↦ by
    rw [← hpB_eq b]
    exact tendsto_finset_sum_real Finset.univ fun a _ ↦ tendsto_const_nhds.mul (htW a b)
  refine ⟨hWε_pos, hWε_sum, htW, htpB, tendsto_finset_sum_real Finset.univ fun a _ ↦
    tendsto_finset_sum_real Finset.univ fun b _ ↦ tendsto_persp_pos hf_cont (hp_pos a)
      (htW a b) (htpB b) (hW_nn a b) (hpB_pos b) (fun ε hε ↦ hWε_pos ε hε a b)
      fun ε hε ↦ lt_of_lt_of_le (mul_pos (hp_pos a) (hWε_pos ε hε a b))
        (Finset.single_le_sum (fun a' _ ↦ (mul_pos (hp_pos a') (hWε_pos ε hε a' b)).le)
          (Finset.mem_univ a))⟩

private lemma subadditive_fDiv_markov_of_pos_sum {f : ℝ → ℝ} (hf1 : f 1 = 0)
    (htheta : ∀ {α β : Type u} [Fintype α] [Fintype β] (p : α → ℝ) (W : α → β → ℝ),
      (∀ x, 0 < p x) → ∑ x, p x = 1 → (∀ x y, 0 < W x y) → (∀ x, ∑ y, W x y = 1) →
      ConcaveOn ℝ {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1} (thetaFunctional f p W))
    {α' β' γ' : Type u} [Fintype α'] [Fintype β'] [Fintype γ']
    [Nonempty α'] [Nonempty β'] [Nonempty γ']
    (pX : PMF α') (pY : PMF β') (pZ : PMF γ') (pXY : PMF (α' × β')) (pXZ : PMF (α' × γ'))
    (pYZ : PMF (β' × γ')) (pXYZ : PMF (α' × (β' × γ')))
    (hpX : ∀ x, pX x ≠ 0) (hpY : ∀ y, pY y ≠ 0) (hpZ : ∀ z, pZ z ≠ 0)
    (hXY_x : ∀ x, ∑ y : β', pXY (x, y) = pX x) (hXY_y : ∀ y, ∑ x : α', pXY (x, y) = pY y)
    (hXZ_x : ∀ x, ∑ z : γ', pXZ (x, z) = pX x) (hXZ_z : ∀ z, ∑ x : α', pXZ (x, z) = pZ z)
    (hXYZ_yz : ∀ y z, ∑ x : α', pXYZ (x, (y, z)) = pYZ (y, z))
    (hmk : ∀ x y z, pXYZ (x, (y, z)) * pX x = pXY (x, y) * pXZ (x, z))
    (hcont : ContinuousOn f (Set.Ici 0) ∨
      ((∀ x y, pXY (x, y) ≠ 0) ∧ (∀ x z, pXZ (x, z) ≠ 0))) :
    (∑ xyz : α' × (β' × γ'), if (pX.prod pYZ) xyz = 0 then 0 else
        ((pX.prod pYZ) xyz).toReal * f ((pXYZ xyz).toReal / ((pX.prod pYZ) xyz).toReal)) ≤
      (∑ xy : α' × β', if (pX.prod pY) xy = 0 then 0 else
          ((pX.prod pY) xy).toReal * f ((pXY xy).toReal / ((pX.prod pY) xy).toReal)) +
        (∑ xz : α' × γ', if (pX.prod pZ) xz = 0 then 0 else
          ((pX.prod pZ) xz).toReal * f ((pXZ xz).toReal / ((pX.prod pZ) xz).toReal)) := by
  let p : α' → ℝ := fun x ↦ (pX x).toReal
  let WY : α' → β' → ℝ := fun x y ↦ (pXY (x, y)).toReal / p x
  let WZ : α' → γ' → ℝ := fun x z ↦ (pXZ (x, z)).toReal / p x
  have hp_pos : ∀ x, 0 < p x := fun x ↦ ENNReal.toReal_pos (hpX x) (pX.apply_ne_top x)
  have hp_sum : ∑ x, p x = 1 := pX.sum_toReal_eq_one
  have hWY_nn : ∀ x y, 0 ≤ WY x y := fun x y ↦ div_nonneg ENNReal.toReal_nonneg (hp_pos x).le
  have hWZ_nn : ∀ x z, 0 ≤ WZ x z := fun x z ↦ div_nonneg ENNReal.toReal_nonneg (hp_pos x).le
  have hWY_sum : ∀ x, ∑ y, WY x y = 1 := fun x ↦ by
    rw [← Finset.sum_div, div_eq_one_iff_eq (hp_pos x).ne']
    exact sum_toReal_eq (fun y ↦ pXY.apply_ne_top (x, y)) (hXY_x x)
  have hWZ_sum : ∀ x, ∑ z, WZ x z = 1 := fun x ↦ by
    rw [← Finset.sum_div, div_eq_one_iff_eq (hp_pos x).ne']
    exact sum_toReal_eq (fun z ↦ pXZ.apply_ne_top (x, z)) (hXZ_x x)
  have hpY_eq : ∀ y, ∑ x, p x * WY x y = (pY y).toReal := fun y ↦ by
    simp_rw [show ∀ x : α', p x * WY x y = (pXY (x, y)).toReal from
      fun x ↦ mul_div_cancel₀ _ (hp_pos x).ne']
    exact sum_toReal_eq (fun x ↦ pXY.apply_ne_top (x, y)) (hXY_y y)
  have hpZ_eq : ∀ z, ∑ x, p x * WZ x z = (pZ z).toReal := fun z ↦ by
    simp_rw [show ∀ x : α', p x * WZ x z = (pXZ (x, z)).toReal from
      fun x ↦ mul_div_cancel₀ _ (hp_pos x).ne']
    exact sum_toReal_eq (fun x ↦ pXZ.apply_ne_top (x, z)) (hXZ_z z)
  have hpXYZ_eq : ∀ x y z, p x * WY x y * WZ x z = (pXYZ (x, (y, z))).toReal := fun x y z ↦ by
    have hmk_r := congrArg ENNReal.toReal (hmk x y z)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hmk_r
    dsimp [WY, WZ]; rw [mul_div_cancel₀ _ (hp_pos x).ne', mul_div_assoc', ← hmk_r,
      mul_div_cancel_right₀ _ (hp_pos x).ne']
  have hpYZ_eq : ∀ y z, ∑ x, p x * WY x y * WZ x z = (pYZ (y, z)).toReal := fun y z ↦ by
    simp_rw [hpXYZ_eq]; exact sum_toReal_eq (fun x ↦ pXYZ.apply_ne_top (x, (y, z))) (hXYZ_yz y z)
  have hL_eq :
      (∑ xyz : α' × (β' × γ'), if (pX.prod pYZ) xyz = 0 then 0 else
          ((pX.prod pYZ) xyz).toReal * f ((pXYZ xyz).toReal / ((pX.prod pYZ) xyz).toReal)) =
      ∑ x : α', ∑ y : β', ∑ z : γ', if pYZ (y, z) = 0 then 0 else (p x * (pYZ (y, z)).toReal) *
        f ((p x * WY x y * WZ x z) / (p x * (pYZ (y, z)).toReal)) := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hyz : pYZ (y, z) = 0
    · simp [PMF.prod_apply, hyz]
    · have hnz : (pX.prod pYZ) (x, (y, z)) ≠ 0 := by simp [PMF.prod_apply, hpX x, hyz]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnz, ite_eq_right_iff.mpr fun h ↦ absurd h hyz,
        PMF.prod_apply, ENNReal.toReal_mul, hpXYZ_eq x y z]
  rw [hL_eq,
    sum_prod_fDiv_pos f pX pY pXY hpX hpY WY (fun x y ↦ (mul_div_cancel₀ _ (hp_pos x).ne').symm),
    sum_prod_fDiv_pos f pX pZ pXZ hpX hpZ WZ (fun x z ↦ (mul_div_cancel₀ _ (hp_pos x).ne').symm)]
  rcases hcont with hf_cont | ⟨hposXY, hposXZ⟩
  · let WYε : ℝ → α' → β' → ℝ := fun ε x y ↦ (1 - ε) * WY x y + ε / Fintype.card β'
    let WZε : ℝ → α' → γ' → ℝ := fun ε x z ↦ (1 - ε) * WZ x z + ε / Fintype.card γ'
    let pYε : ℝ → β' → ℝ := fun ε y ↦ ∑ x : α', p x * WYε ε x y
    let pZε : ℝ → γ' → ℝ := fun ε z ↦ ∑ x : α', p x * WZε ε x z
    let pYZε : ℝ → β' → γ' → ℝ := fun ε y z ↦ ∑ x : α', p x * WYε ε x y * WZε ε x z
    obtain ⟨hWYε_pos, hWYε_sum, htend_WY, -, htend_R1⟩ :=
      tendsto_sum_persp_channel hf_cont hp_pos hWY_nn hWY_sum
        (fun y ↦ ENNReal.toReal_pos (hpY y) (pY.apply_ne_top y)) hpY_eq
    obtain ⟨hWZε_pos, hWZε_sum, htend_WZ, -, htend_R2⟩ :=
      tendsto_sum_persp_channel hf_cont hp_pos hWZ_nn hWZ_sum
        (fun z ↦ ENNReal.toReal_pos (hpZ z) (pZ.apply_ne_top z)) hpZ_eq
    have hineq_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ∑ x : α', ∑ y : β', ∑ z : γ',
            (p x * pYZε ε y z) * f ((p x * WYε ε x y * WZε ε x z) / (p x * pYZε ε y z)) ≤
          (∑ x : α', ∑ y : β', (p x * pYε ε y) * f ((p x * WYε ε x y) / (p x * pYε ε y))) +
            (∑ x : α', ∑ z : γ', (p x * pZε ε z) * f ((p x * WZε ε x z) / (p x * pZε ε z))) :=
      fun ε hε ↦ thetaFunctional_markov_ineq f hf1 p hp_pos hp_sum (WYε ε) (hWYε_pos ε hε)
        (WZε ε) (hWZε_pos ε hε) (hWZε_sum ε)
        (htheta p (WYε ε) hp_pos hp_sum (hWYε_pos ε hε) (hWYε_sum ε))
    have htend_pYZ : ∀ y z, Tendsto (fun ε ↦ pYZε ε y z) (𝓝[>] 0) (𝓝 (pYZ (y, z)).toReal) :=
      fun y z ↦ by
        rw [← hpYZ_eq y z]
        exact tendsto_finset_sum_real Finset.univ fun x _ ↦
          (tendsto_const_nhds.mul (htend_WY x y)).mul (htend_WZ x z)
    have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    have htend_L :
        Tendsto (fun ε ↦ ∑ x : α', ∑ y : β', ∑ z : γ',
            (p x * pYZε ε y z) * f ((p x * WYε ε x y * WZε ε x z) / (p x * pYZε ε y z)))
          (𝓝[>] 0) (𝓝 (∑ x : α', ∑ y : β', ∑ z : γ', if pYZ (y, z) = 0 then 0 else
            (p x * (pYZ (y, z)).toReal) *
              f ((p x * WY x y * WZ x z) / (p x * (pYZ (y, z)).toReal)))) :=
      tendsto_finset_sum_real Finset.univ fun x _ ↦ tendsto_finset_sum_real Finset.univ fun y _ ↦
        tendsto_finset_sum_real Finset.univ fun z _ ↦ by
          by_cases hyz : pYZ (y, z) = 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyz h]
            have hrat : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 < pYZε ε y z ∧
                (p x * WYε ε x y * WZε ε x z) / (p x * pYZε ε y z) ∈
                  Set.Icc (0 : ℝ) (1 / p x) := fun ε hε ↦ by
              have hle := Finset.single_le_sum (f := fun x' ↦ p x' * WYε ε x' y * WZε ε x' z)
                (fun x' _ ↦ (mul_pos (mul_pos (hp_pos x') (hWYε_pos ε hε x' y))
                  (hWZε_pos ε hε x' z)).le) (Finset.mem_univ x)
              have hpYZp : 0 < pYZε ε y z := lt_of_lt_of_le
                (mul_pos (mul_pos (hp_pos x) (hWYε_pos ε hε x y)) (hWZε_pos ε hε x z)) hle
              refine ⟨hpYZp, (div_pos (mul_pos (mul_pos (hp_pos x) (hWYε_pos ε hε x y))
                (hWZε_pos ε hε x z)) (mul_pos (hp_pos x) hpYZp)).le, ?_⟩
              have hdiv := div_le_div_of_nonneg_right hle (mul_pos (hp_pos x) hpYZp).le
              rwa [div_mul_cancel_right₀ hpYZp.ne', ← one_div] at hdiv
            obtain ⟨C, hC⟩ :=
              (isCompact_Icc (a := (0 : ℝ)) (b := 1 / p x)).exists_bound_of_continuousOn
                (hf_cont.mono fun _ ht ↦ ht.1)
            have hup : Tendsto (fun ε ↦ (p x * pYZε ε y z) * C) (𝓝[>] 0) (𝓝 0) := by
              simpa [hyz] using (tendsto_const_nhds.mul (htend_pYZ y z)).mul_const C
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hup.neg) hup
              (Eventually.mono hIoo_mem fun ε hε ↦ by
                obtain ⟨hpYZp, hm⟩ := hrat ε hε
                have hlo := (abs_le.mp (by simpa [Real.norm_eq_abs] using hC _ hm)).1
                linarith [mul_le_mul_of_nonneg_left hlo (mul_pos (hp_pos x) hpYZp).le])
              (Eventually.mono hIoo_mem fun ε hε ↦ by
                obtain ⟨hpYZp, hm⟩ := hrat ε hε
                have hhi := (abs_le.mp (by simpa [Real.norm_eq_abs] using hC _ hm)).2
                exact mul_le_mul_of_nonneg_left hhi (mul_pos (hp_pos x) hpYZp).le)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyz]
            simpa only [mul_assoc] using tendsto_persp_pos hf_cont (hp_pos x)
              ((htend_WY x y).mul (htend_WZ x z)) (htend_pYZ y z)
              (mul_nonneg (hWY_nn x y) (hWZ_nn x z))
              (ENNReal.toReal_pos hyz (pYZ.apply_ne_top (y, z)))
              (fun ε hε ↦ mul_pos (hWYε_pos ε hε x y) (hWZε_pos ε hε x z))
              fun ε hε ↦ lt_of_lt_of_le
                (mul_pos (mul_pos (hp_pos x) (hWYε_pos ε hε x y)) (hWZε_pos ε hε x z))
                (Finset.single_le_sum (f := fun x' ↦ p x' * WYε ε x' y * WZε ε x' z)
                  (fun x' _ ↦ (mul_pos (mul_pos (hp_pos x') (hWYε_pos ε hε x' y))
                    (hWZε_pos ε hε x' z)).le)
                  (Finset.mem_univ x))
    exact le_of_tendsto_of_tendsto htend_L (htend_R1.add htend_R2)
      (Eventually.mono hIoo_mem hineq_eps)
  · have hWY_pos : ∀ x y, 0 < WY x y := fun x y ↦
      div_pos (ENNReal.toReal_pos (hposXY x y) (pXY.apply_ne_top (x, y))) (hp_pos x)
    have hWZ_pos : ∀ x z, 0 < WZ x z := fun x z ↦
      div_pos (ENNReal.toReal_pos (hposXZ x z) (pXZ.apply_ne_top (x, z))) (hp_pos x)
    have hposYZ : ∀ y z, pYZ (y, z) ≠ 0 := fun y z h0 ↦ by
      obtain ⟨x₀⟩ := ‹Nonempty α'›
      have hle : pXYZ (x₀, (y, z)) ≤ pYZ (y, z) := by
        rw [← hXYZ_yz y z]
        exact Finset.single_le_sum (f := fun x' ↦ pXYZ (x', (y, z)))
          (fun _ _ ↦ zero_le) (Finset.mem_univ x₀)
      have hmk_eq := hmk x₀ y z; rw [le_zero_iff.mp (hle.trans_eq h0), zero_mul] at hmk_eq
      exact absurd hmk_eq.symm (mul_ne_zero (hposXY x₀ y) (hposXZ x₀ z))
    have hineq := thetaFunctional_markov_ineq f hf1 p hp_pos hp_sum WY hWY_pos
      WZ hWZ_pos hWZ_sum (htheta p WY hp_pos hp_sum hWY_pos hWY_sum)
    simp_rw [hpY_eq, hpZ_eq, hpYZ_eq] at hineq
    rwa [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hposYZ y z)]

private lemma subadditive_fDiv_markov_continuousOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (htheta : ∀ {α β : Type u} [Fintype α] [Fintype β] (p : α → ℝ) (W : α → β → ℝ),
      (∀ x, 0 < p x) → ∑ x, p x = 1 → (∀ x y, 0 < W x y) → (∀ x, ∑ y, W x y = 1) →
      ConcaveOn ℝ {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1} (thetaFunctional f p W))
    {α' β' γ' : Type u} [Fintype α'] [Fintype β'] [Fintype γ']
    [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ'] [MeasurableSingletonClass α']
    [MeasurableSingletonClass β'] [MeasurableSingletonClass γ']
    [Nonempty α'] [Nonempty β'] [Nonempty γ']
    (pX : PMF α') (pY : PMF β') (pZ : PMF γ') (pXY : PMF (α' × β')) (pXZ : PMF (α' × γ'))
    (pYZ : PMF (β' × γ')) (pXYZ : PMF (α' × (β' × γ')))
    (hpX : ∀ x, pX x ≠ 0) (hpY : ∀ y, pY y ≠ 0) (hpZ : ∀ z, pZ z ≠ 0)
    (hXY_x : ∀ x, ∑ y : β', pXY (x, y) = pX x) (hXY_y : ∀ y, ∑ x : α', pXY (x, y) = pY y)
    (hXZ_x : ∀ x, ∑ z : γ', pXZ (x, z) = pX x) (hXZ_z : ∀ z, ∑ x : α', pXZ (x, z) = pZ z)
    (hXYZ_yz : ∀ y z, ∑ x : α', pXYZ (x, (y, z)) = pYZ (y, z))
    (hmk : ∀ x y z, pXYZ (x, (y, z)) * pX x = pXY (x, y) * pXZ (x, z)) :
    InformationTheory.fDiv f pXYZ.toMeasure (pX.prod pYZ).toMeasure ≤
      InformationTheory.fDiv f pXY.toMeasure (pX.prod pY).toMeasure +
        InformationTheory.fDiv f pXZ.toMeasure (pX.prod pZ).toMeasure := by
  have hf_cont0 : ContinuousWithinAt f (Set.Ici 0) 0 := hf_cont 0 (le_refl 0)
  have hpXYZ_ac : ∀ xyz : α' × (β' × γ'), (pX.prod pYZ) xyz = 0 → pXYZ xyz = 0 := by
    rintro ⟨x, ⟨y, z⟩⟩ h0
    simp only [PMF.prod_apply, mul_eq_zero, hpX x, false_or] at h0
    have hle : pXYZ (x, (y, z)) ≤ pYZ (y, z) := by
      rw [← hXYZ_yz y z]
      exact Finset.single_le_sum (f := fun x' ↦ pXYZ (x', (y, z)))
        (fun _ _ ↦ zero_le) (Finset.mem_univ x)
    exact le_zero_iff.mp (hle.trans_eq h0)
  rw [InformationTheory.fDiv_PMF_eq_ofReal_sum hf hf1 hf_cont0 pXYZ (pX.prod pYZ) hpXYZ_ac,
    InformationTheory.fDiv_PMF_eq_ofReal_sum hf hf1 hf_cont0 pXY (pX.prod pY)
      (fun ⟨x, y⟩ h0 ↦ absurd h0 (by simp [PMF.prod_apply, hpX x, hpY y])),
    InformationTheory.fDiv_PMF_eq_ofReal_sum hf hf1 hf_cont0 pXZ (pX.prod pZ)
      (fun ⟨x, z⟩ h0 ↦ absurd h0 (by simp [PMF.prod_apply, hpX x, hpZ z]))]
  exact (ENNReal.ofReal_le_ofReal (subadditive_fDiv_markov_of_pos_sum hf1 htheta pX pY pZ pXY pXZ
    pYZ pXYZ hpX hpY hpZ hXY_x hXY_y hXZ_x hXZ_z hXYZ_yz hmk (Or.inl hf_cont))).trans
    ENNReal.ofReal_add_le

private lemma fDiv_eq_top_of_zero_pair {A B : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hat0 : InformationTheory.fDivAtZero f = ⊤) (pA : PMF A) (pB : PMF B) (pAB : PMF (A × B))
    (hpA : ∀ a, pA a ≠ 0) (hpB : ∀ b, pB b ≠ 0) {a₀ : A} {b₀ : B} (h0 : pAB (a₀, b₀) = 0) :
    InformationTheory.fDiv f pAB.toMeasure (pA.prod pB).toMeasure = ⊤ := by
  classical
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  have hac : pAB.toMeasure ≪ (pA.prod pB).toMeasure := pmf_absolutelyContinuous_of_zero
    fun ⟨a, b⟩ hab ↦ by simp [PMF.prod_apply, hpA a, hpB b] at hab
  rw [InformationTheory.fDiv_of_ac f hac, lintegral_fintype, eq_top_iff]
  have hq_meas : (pA.prod pB).toMeasure {(a₀, b₀)} = pA a₀ * pB b₀ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply]
  have hp_meas : pAB.toMeasure {(a₀, b₀)} = 0 := by
    rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hq_ne : (pA.prod pB).toMeasure {(a₀, b₀)} ≠ 0 := by
    rw [hq_meas]; exact mul_ne_zero (hpA a₀) (hpB b₀)
  have hterm : InformationTheory.fDivIntegrand f
      ((pAB.toMeasure.rnDeriv (pA.prod pB).toMeasure (a₀, b₀)).toReal) *
        (pA.prod pB).toMeasure {(a₀, b₀)} = ⊤ := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hq_ne (measure_ne_top (pA.prod pB).toMeasure _),
      hp_meas, ENNReal.zero_div, ENNReal.toReal_zero,
      fDivIntegrand_zero_eq_top_of_fDivAtZero hf hat0, hq_meas,
      ENNReal.top_mul (mul_ne_zero (hpA a₀) (hpB b₀))]
  exact (le_of_eq hterm.symm).trans (Finset.single_le_sum (f := fun ab ↦
    InformationTheory.fDivIntegrand f
      ((pAB.toMeasure.rnDeriv (pA.prod pB).toMeasure ab).toReal) *
      (pA.prod pB).toMeasure {ab}) (fun _ _ ↦ zero_le) (Finset.mem_univ (a₀, b₀)))

private lemma subadditive_fDiv_markov {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (htheta : ∀ {α β : Type u} [Fintype α] [Fintype β] (p : α → ℝ) (W : α → β → ℝ),
      (∀ x, 0 < p x) → ∑ x, p x = 1 → (∀ x y, 0 < W x y) → (∀ x, ∑ y, W x y = 1) →
      ConcaveOn ℝ {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1} (thetaFunctional f p W))
    {α' β' γ' : Type u} [Fintype α'] [Fintype β'] [Fintype γ']
    [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ'] [MeasurableSingletonClass α']
    [MeasurableSingletonClass β'] [MeasurableSingletonClass γ']
    [Nonempty α'] [Nonempty β'] [Nonempty γ']
    (pX : PMF α') (pY : PMF β') (pZ : PMF γ') (pXY : PMF (α' × β')) (pXZ : PMF (α' × γ'))
    (pYZ : PMF (β' × γ')) (pXYZ : PMF (α' × (β' × γ')))
    (hpX : ∀ x, pX x ≠ 0) (hpY : ∀ y, pY y ≠ 0) (hpZ : ∀ z, pZ z ≠ 0)
    (hXY_x : ∀ x, ∑ y : β', pXY (x, y) = pX x) (hXY_y : ∀ y, ∑ x : α', pXY (x, y) = pY y)
    (hXZ_x : ∀ x, ∑ z : γ', pXZ (x, z) = pX x) (hXZ_z : ∀ z, ∑ x : α', pXZ (x, z) = pZ z)
    (hXYZ_yz : ∀ y z, ∑ x : α', pXYZ (x, (y, z)) = pYZ (y, z))
    (hmk : ∀ x y z, pXYZ (x, (y, z)) * pX x = pXY (x, y) * pXZ (x, z)) :
    InformationTheory.fDiv f pXYZ.toMeasure (pX.prod pYZ).toMeasure ≤
      InformationTheory.fDiv f pXY.toMeasure (pX.prod pY).toMeasure +
        InformationTheory.fDiv f pXZ.toMeasure (pX.prod pZ).toMeasure := by
  classical
  by_cases hat0 : InformationTheory.fDivAtZero f = ⊤
  · by_cases hposXY : ∀ (x : α') (y : β'), pXY (x, y) ≠ 0
    · by_cases hposXZ : ∀ (x : α') (z : γ'), pXZ (x, z) ≠ 0
      · have hposXYZ : ∀ xyz : α' × (β' × γ'), pXYZ xyz ≠ 0 := by
          rintro ⟨x, ⟨y, z⟩⟩ h0; have hmk_eq := hmk x y z; rw [h0, zero_mul] at hmk_eq
          exact absurd hmk_eq.symm (mul_ne_zero (hposXY x y) (hposXZ x z))
        have hposYZ : ∀ yz : β' × γ', pYZ yz ≠ 0 := by
          rintro ⟨y, z⟩ h0; obtain ⟨x₀⟩ := ‹Nonempty α'›
          have hle : pXYZ (x₀, (y, z)) ≤ pYZ (y, z) := by
            rw [← hXYZ_yz y z]
            exact Finset.single_le_sum (f := fun x' ↦ pXYZ (x', (y, z)))
              (fun _ _ ↦ zero_le) (Finset.mem_univ x₀)
          exact hposXYZ (x₀, (y, z)) (le_zero_iff.mp (hle.trans_eq h0))
        have hpos_pYZ : ∀ xyz, (pX.prod pYZ) xyz ≠ 0 :=
          fun ⟨x, yz⟩ ↦ by simp [PMF.prod_apply, hpX x, hposYZ yz]
        have hpos_pXY : ∀ xy, (pX.prod pY) xy ≠ 0 :=
          fun ⟨x, y⟩ ↦ by simp [PMF.prod_apply, hpX x, hpY y]
        have hpos_pXZ : ∀ xz, (pX.prod pZ) xz ≠ 0 :=
          fun ⟨x, z⟩ ↦ by simp [PMF.prod_apply, hpX x, hpZ z]
        rw [fDiv_PMF_eq_ofReal_sum_of_pos hf hf1 pXYZ (pX.prod pYZ) hposXYZ hpos_pYZ,
          fDiv_PMF_eq_ofReal_sum_of_pos hf hf1 pXY (pX.prod pY)
            (fun ⟨x, y⟩ ↦ hposXY x y) hpos_pXY,
          fDiv_PMF_eq_ofReal_sum_of_pos hf hf1 pXZ (pX.prod pZ)
            (fun ⟨x, z⟩ ↦ hposXZ x z) hpos_pXZ,
          Finset.sum_congr rfl (fun xyz _ ↦
            (ite_eq_right_iff.mpr fun h ↦ absurd h (hpos_pYZ xyz)).symm),
          Finset.sum_congr rfl (fun xy _ ↦
            (ite_eq_right_iff.mpr fun h ↦ absurd h (hpos_pXY xy)).symm),
          Finset.sum_congr rfl (fun xz _ ↦
            (ite_eq_right_iff.mpr fun h ↦ absurd h (hpos_pXZ xz)).symm)]
        exact (ENNReal.ofReal_le_ofReal (subadditive_fDiv_markov_of_pos_sum hf1 htheta pX pY pZ
          pXY pXZ pYZ pXYZ hpX hpY hpZ hXY_x hXY_y hXZ_x hXZ_z hXYZ_yz hmk
          (Or.inr ⟨hposXY, hposXZ⟩))).trans ENNReal.ofReal_add_le
      · push Not at hposXZ; obtain ⟨x₀, z₀, h0⟩ := hposXZ
        rw [fDiv_eq_top_of_zero_pair hf hat0 pX pZ pXZ hpX hpZ h0, add_top]; exact le_top
    · push Not at hposXY; obtain ⟨x₀, y₀, h0⟩ := hposXY
      rw [fDiv_eq_top_of_zero_pair hf hat0 pX pY pXY hpX hpY h0, top_add]; exact le_top
  · set f₀ : ℝ := (InformationTheory.fDivAtZero f).toReal
    let fExt : ℝ → ℝ := fun t ↦ if t = 0 then f₀ else f t
    have hf₀_eq : InformationTheory.fDivAtZero f = (f₀ : EReal) :=
      (EReal.coe_toReal hat0 (InformationTheory.fDivAtZero_ne_bot hf)).symm
    have ht0_f : Tendsto f (𝓝[>] 0) (𝓝 f₀) :=
      EReal.tendsto_coe.mp (hf₀_eq ▸ InformationTheory.tendsto_fDivAtZero hf)
    have hfExt_cvx : ConvexOn ℝ (Set.Ioi 0) fExt :=
      ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ by
        have hxy_pos : 0 < a * x + b * y := by
          simpa [smul_eq_mul] using (convex_Ioi (0 : ℝ)) hx hy ha hb hab
        simp only [smul_eq_mul, fExt, ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne',
          ite_eq_right_iff.mpr fun h ↦ absurd h hy.ne',
          ite_eq_right_iff.mpr fun h ↦ absurd h hxy_pos.ne']
        exact hf.2 hx hy ha hb hab⟩
    have hfExt_cont : ContinuousOn fExt (Set.Ici 0) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [Metric.continuousWithinAt_iff]; intro ε hε
        obtain ⟨δ, hδ, hdist⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht0_f ε hε
        refine ⟨δ, hδ, fun s hs hsd ↦ ?_⟩
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · simpa [fExt, dist_self] using hε
        · simpa [fExt, hs_pos.ne'] using hdist hs_pos hsd
      · exact ((hfExt_cvx.continuousOn isOpen_Ioi).continuousAt
          (isOpen_Ioi.mem_nhds ht_pos)).continuousWithinAt
    have htheta_ext : ∀ {α β : Type u} [Fintype α] [Fintype β] (p : α → ℝ) (W : α → β → ℝ),
        (∀ x, 0 < p x) → ∑ x, p x = 1 → (∀ x y, 0 < W x y) → (∀ x, ∑ y, W x y = 1) →
        ConcaveOn ℝ {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1} (thetaFunctional fExt p W) := by
      intro α β _ _ p W hp_pos hp_sum hW_pos hW_sum
      have hconc := htheta p W hp_pos hp_sum hW_pos hW_sum
      have heq_on : Set.EqOn (thetaFunctional fExt p W) (thetaFunctional f p W)
          {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1} := fun r hr ↦ by
        have hne : Nonempty α := by
          by_contra! hemp; have h1 := hr.2; simp [Finset.univ_eq_empty] at h1
        obtain ⟨x₀⟩ := hne; simp only [thetaFunctional_apply]; congr 1
        · refine Finset.sum_congr rfl fun y _ ↦ congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
          have hrY := lt_of_lt_of_le (mul_pos (hr.1 x₀) (hW_pos x₀ y))
            (Finset.single_le_sum (fun x' _ ↦ (mul_pos (hr.1 x') (hW_pos x' y)).le)
              (Finset.mem_univ x₀))
          simp [fExt, (div_pos (div_pos (mul_pos (hr.1 x) (hW_pos x y)) hrY) (hp_pos x)).ne']
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [fExt, (div_pos (hr.1 x) (hp_pos x)).ne']
      refine ⟨hconc.1, fun r₀ hr₀ r₁ hr₁ a b ha hb hab ↦ ?_⟩
      rw [heq_on hr₀, heq_on hr₁, heq_on (hconc.1 hr₀ hr₁ ha hb hab)]
      exact hconc.2 hr₀ hr₁ ha hb hab
    rw [fDiv_eq_fDiv_if_zero hf1 f₀ pXYZ.toMeasure, fDiv_eq_fDiv_if_zero hf1 f₀ pXY.toMeasure,
      fDiv_eq_fDiv_if_zero hf1 f₀ pXZ.toMeasure]
    exact subadditive_fDiv_markov_continuousOn hfExt_cvx (by simp [fExt, hf1]) hfExt_cont
      htheta_ext pX pY pZ pXY pXZ pYZ pXYZ hpX hpY hpZ hXY_x hXY_y hXZ_x hXZ_z hXYZ_yz hmk

private lemma mutualFInfoRV_subadditive_via_support {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hcore : ∀ {α' β' γ' : Type u} [Fintype α'] [Fintype β'] [Fintype γ']
      [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ'] [MeasurableSingletonClass α']
      [MeasurableSingletonClass β'] [MeasurableSingletonClass γ']
      [Nonempty α'] [Nonempty β'] [Nonempty γ']
      (pX : PMF α') (pY : PMF β') (pZ : PMF γ') (pXY : PMF (α' × β')) (pXZ : PMF (α' × γ'))
      (pYZ : PMF (β' × γ')) (pXYZ : PMF (α' × (β' × γ'))),
      (∀ x, pX x ≠ 0) → (∀ y, pY y ≠ 0) → (∀ z, pZ z ≠ 0) →
      (∀ x, ∑ y : β', pXY (x, y) = pX x) → (∀ y, ∑ x : α', pXY (x, y) = pY y) →
      (∀ x, ∑ z : γ', pXZ (x, z) = pX x) → (∀ z, ∑ x : α', pXZ (x, z) = pZ z) →
      (∀ y z, ∑ x : α', pXYZ (x, (y, z)) = pYZ (y, z)) →
      (∀ x y z, pXYZ (x, (y, z)) * pX x = pXY (x, y) * pXZ (x, z)) →
      InformationTheory.fDiv f pXYZ.toMeasure (pX.prod pYZ).toMeasure ≤
        InformationTheory.fDiv f pXY.toMeasure (pX.prod pY).toMeasure +
          InformationTheory.fDiv f pXZ.toMeasure (pX.prod pZ).toMeasure)
    {Ω α β γ : Type u} [MeasurableSpace Ω] [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hmk : IsMarkovChain P Y X Z) :
    mutualFInfoRV f X (fun ω ↦ (Y ω, Z ω)) P ≤
      mutualFInfoRV f X Y P + mutualFInfoRV f X Z P := by
  classical
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  let _ : Fintype γ := Fintype.ofFinite γ
  let α' : Type u := {x : α // P (X ⁻¹' {x}) ≠ 0}
  let β' : Type u := {y : β // P (Y ⁻¹' {y}) ≠ 0}
  let γ' : Type u := {z : γ // P (Z ⁻¹' {z}) ≠ 0}
  have hsum_X : ∑ x : α', P (X ⁻¹' {x.1}) = 1 := by
    simpa using (measure_sum_restrict_support P X hX MeasurableSet.univ).trans measure_univ
  have hsum_Y : ∑ y : β', P (Y ⁻¹' {y.1}) = 1 := by
    simpa using (measure_sum_restrict_support P Y hY MeasurableSet.univ).trans measure_univ
  have hsum_Z : ∑ z : γ', P (Z ⁻¹' {z.1}) = 1 := by
    simpa using (measure_sum_restrict_support P Z hZ MeasurableSet.univ).trans measure_univ
  have hne_α' : Nonempty α' := by by_contra! h; simp [Finset.univ_eq_empty] at hsum_X
  have hne_β' : Nonempty β' := by by_contra! h; simp [Finset.univ_eq_empty] at hsum_Y
  have hne_γ' : Nonempty γ' := by by_contra! h; simp [Finset.univ_eq_empty] at hsum_Z
  have hsum_XY : ∑ xy : α' × β', P (X ⁻¹' {xy.1.1} ∩ Y ⁻¹' {xy.2.1}) = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : α', ∑ y : β', P (X ⁻¹' {x.1} ∩ Y ⁻¹' {y.1}) = P (X ⁻¹' {x.1}) :=
      fun x ↦ measure_sum_restrict_support P Y hY (hX (measurableSet_singleton x.1))
    simp_rw [h1, hsum_X]
  have hsum_XZ : ∑ xz : α' × γ', P (X ⁻¹' {xz.1.1} ∩ Z ⁻¹' {xz.2.1}) = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : α', ∑ z : γ', P (X ⁻¹' {x.1} ∩ Z ⁻¹' {z.1}) = P (X ⁻¹' {x.1}) :=
      fun x ↦ measure_sum_restrict_support P Z hZ (hX (measurableSet_singleton x.1))
    simp_rw [h1, hsum_X]
  have hsum_YZ : ∑ yz : β' × γ', P (Y ⁻¹' {yz.1.1} ∩ Z ⁻¹' {yz.2.1}) = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ y : β', ∑ z : γ', P (Y ⁻¹' {y.1} ∩ Z ⁻¹' {z.1}) = P (Y ⁻¹' {y.1}) :=
      fun y ↦ measure_sum_restrict_support P Z hZ (hY (measurableSet_singleton y.1))
    simp_rw [h1, hsum_Y]
  have hsum_XYZ : ∑ xyz : α' × (β' × γ'),
      P (X ⁻¹' {xyz.1.1} ∩ Y ⁻¹' {xyz.2.1.1} ∩ Z ⁻¹' {xyz.2.2.1}) = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ (x : α') (y : β'),
        ∑ z : γ', P (X ⁻¹' {x.1} ∩ Y ⁻¹' {y.1} ∩ Z ⁻¹' {z.1}) = P (X ⁻¹' {x.1} ∩ Y ⁻¹' {y.1}) :=
      fun x y ↦ measure_sum_restrict_support P Z hZ
        ((hX (measurableSet_singleton x.1)).inter (hY (measurableSet_singleton y.1)))
    have h2 : ∀ x : α', ∑ y : β', P (X ⁻¹' {x.1} ∩ Y ⁻¹' {y.1}) = P (X ⁻¹' {x.1}) :=
      fun x ↦ measure_sum_restrict_support P Y hY (hX (measurableSet_singleton x.1))
    simp_rw [Fintype.sum_prod_type, h1, h2, hsum_X]
  let pX : PMF α' := PMF.ofFintype (fun x ↦ P (X ⁻¹' {x.1})) hsum_X
  let pY : PMF β' := PMF.ofFintype (fun y ↦ P (Y ⁻¹' {y.1})) hsum_Y
  let pZ : PMF γ' := PMF.ofFintype (fun z ↦ P (Z ⁻¹' {z.1})) hsum_Z
  let pXY : PMF (α' × β') :=
    PMF.ofFintype (fun xy ↦ P (X ⁻¹' {xy.1.1} ∩ Y ⁻¹' {xy.2.1})) hsum_XY
  let pXZ : PMF (α' × γ') :=
    PMF.ofFintype (fun xz ↦ P (X ⁻¹' {xz.1.1} ∩ Z ⁻¹' {xz.2.1})) hsum_XZ
  let pYZ : PMF (β' × γ') :=
    PMF.ofFintype (fun yz ↦ P (Y ⁻¹' {yz.1.1} ∩ Z ⁻¹' {yz.2.1})) hsum_YZ
  let pXYZ : PMF (α' × (β' × γ')) := PMF.ofFintype
    (fun xyz ↦ P (X ⁻¹' {xyz.1.1} ∩ Y ⁻¹' {xyz.2.1.1} ∩ Z ⁻¹' {xyz.2.2.1})) hsum_XYZ
  have hpX_a : ∀ x, pX x = P (X ⁻¹' {x.1}) := fun x ↦ PMF.ofFintype_apply _ x
  have hpY_a : ∀ y, pY y = P (Y ⁻¹' {y.1}) := fun y ↦ PMF.ofFintype_apply _ y
  have hpZ_a : ∀ z, pZ z = P (Z ⁻¹' {z.1}) := fun z ↦ PMF.ofFintype_apply _ z
  have hpXY_a : ∀ x y, pXY (x, y) = P (X ⁻¹' {x.1} ∩ Y ⁻¹' {y.1}) :=
    fun x y ↦ PMF.ofFintype_apply _ (x, y)
  have hpXZ_a : ∀ x z, pXZ (x, z) = P (X ⁻¹' {x.1} ∩ Z ⁻¹' {z.1}) :=
    fun x z ↦ PMF.ofFintype_apply _ (x, z)
  have hpYZ_a : ∀ y z, pYZ (y, z) = P (Y ⁻¹' {y.1} ∩ Z ⁻¹' {z.1}) :=
    fun y z ↦ PMF.ofFintype_apply _ (y, z)
  have hpXYZ_a : ∀ x y z, pXYZ (x, (y, z)) = P (X ⁻¹' {x.1} ∩ Y ⁻¹' {y.1} ∩ Z ⁻¹' {z.1}) :=
    fun x y z ↦ PMF.ofFintype_apply _ (x, (y, z))
  have hpre_YZ : ∀ y z, (fun ω ↦ (Y ω, Z ω)) ⁻¹' {(y, z)} = Y ⁻¹' {y} ∩ Z ⁻¹' {z} :=
    fun _ _ ↦ by ext ω; simp
  have he_YZ : Function.Injective (fun yz : β' × γ' ↦ (yz.1.1, yz.2.1)) := fun _ _ hab ↦
    Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab))
  have hmXY := mutualFInfoRV_eq_fDiv_support hf hX hY Subtype.val_injective Subtype.val_injective
    pX pY pXY hpX_a hpY_a (fun ⟨x, y⟩ ↦ hpXY_a x y)
    (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩) (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩)
  have hmXZ := mutualFInfoRV_eq_fDiv_support hf hX hZ Subtype.val_injective Subtype.val_injective
    pX pZ pXZ hpX_a hpZ_a (fun ⟨x, z⟩ ↦ hpXZ_a x z)
    (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩) (fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩)
  have hmXYZ := mutualFInfoRV_eq_fDiv_support hf hX (hY.prodMk hZ) Subtype.val_injective he_YZ
    pX pYZ pXYZ hpX_a (fun ⟨y, z⟩ ↦ by rw [hpYZ_a, hpre_YZ])
    (fun ⟨x, ⟨y, z⟩⟩ ↦ by rw [hpXYZ_a, hpre_YZ, Set.inter_assoc])
    (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩) fun ⟨y, z⟩ hyz ↦ by
      rw [hpre_YZ] at hyz
      exact ⟨(⟨y, fun h ↦ hyz (measure_mono_null Set.inter_subset_left h)⟩,
        ⟨z, fun h ↦ hyz (measure_mono_null Set.inter_subset_right h)⟩), rfl⟩
  rw [hmXYZ, hmXY, hmXZ]
  refine hcore pX pY pZ pXY pXZ pYZ pXYZ
    (fun x ↦ (hpX_a x).symm ▸ x.2) (fun y ↦ (hpY_a y).symm ▸ y.2) (fun z ↦ (hpZ_a z).symm ▸ z.2)
    (fun x ↦ by simp_rw [hpXY_a, hpX_a]
                exact measure_sum_restrict_support P Y hY (hX (measurableSet_singleton x.1)))
    (fun y ↦ by simp_rw [hpXY_a, hpY_a, Set.inter_comm (X ⁻¹' _)]
                exact measure_sum_restrict_support P X hX (hY (measurableSet_singleton y.1)))
    (fun x ↦ by simp_rw [hpXZ_a, hpX_a]
                exact measure_sum_restrict_support P Z hZ (hX (measurableSet_singleton x.1)))
    (fun z ↦ by simp_rw [hpXZ_a, hpZ_a, Set.inter_comm (X ⁻¹' _)]
                exact measure_sum_restrict_support P X hX (hZ (measurableSet_singleton z.1)))
    (fun y z ↦ by simp_rw [hpXYZ_a, hpYZ_a, Set.inter_assoc, Set.inter_comm (X ⁻¹' _)]
                  exact measure_sum_restrict_support P X hX
                    ((hY (measurableSet_singleton y.1)).inter (hZ (measurableSet_singleton z.1))))
    fun x y z ↦ by
      rw [hpXYZ_a, hpX_a, hpXY_a, hpXZ_a]; exact (isMarkovChain_iff P Y X Z).mp hmk x.1 y.1 z.1

/-- **Bridge from concavity of $\Theta_{p_X, W}$ to `IsSubadditiveFGenerator`**: if `f` is convex
on `(0, ∞)` with `f 1 = 0` and `thetaFunctional f p W` is concave on the positive probability
simplex for every finite-alphabet strictly positive `p` and strictly positive channel `W`, then
`IsSubadditiveFGenerator.{u} f`. -/
theorem isSubadditiveFGenerator_of_concaveOn_thetaFunctional {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (htheta : ∀ {α β : Type u} [Fintype α] [Fintype β] (p : α → ℝ) (W : α → β → ℝ),
      (∀ x, 0 < p x) → ∑ x, p x = 1 → (∀ x y, 0 < W x y) → (∀ x, ∑ y, W x y = 1) →
      ConcaveOn ℝ {r : α → ℝ | (∀ x, 0 < r x) ∧ ∑ x, r x = 1} (thetaFunctional f p W)) :
    IsSubadditiveFGenerator.{u} f :=
  (isSubadditiveFGenerator_iff f).mpr ⟨hf, hf1, fun P _ X Y Z hX hY hZ hmk ↦
    mutualFInfoRV_subadditive_via_support hf
      (fun pX pY pZ pXY pXZ pYZ pXYZ ↦
        subadditive_fDiv_markov hf hf1 (fun p W ↦ htheta p W) pX pY pZ pXY pXZ pYZ pXYZ)
      P X Y Z hX hY hZ hmk⟩

/-- **Fourth-order differential sufficient condition for subadditivity (on `(0, ∞)`)**:
if `f` is convex on `(0, ∞)` with `f 1 = 0`, four times continuously differentiable on `(0, ∞)`,
and `g(x) = x^2 f''(x)` satisfies `g''(x) < 0` and the Theorem 1 bound on `(0, ∞)`, then
`IsSubadditiveFGenerator.{u} f`. -/
theorem isSubadditiveFGenerator_of_diff_cond_Ioi {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c4 : ContDiffOn ℝ 4 f (Set.Ioi 0))
    (hg_neg : ∀ x > 0, deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t)) x < 0)
    (hbound : ∃ η_g > 0, ∃ ℓ_g : ℝ, ∀ x > 0,
      (x ^ 2 * deriv (deriv f) x) +
        2 * (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t) x - η_g) ^ 2 /
          (-deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t)) x) ≤
        2 * η_g + (x - 1) * ℓ_g) :
    IsSubadditiveFGenerator.{u} f :=
  isSubadditiveFGenerator_of_concaveOn_thetaFunctional hf hf1
    fun p W hp_pos hp_sum hW_pos hW_sum ↦
      concaveOn_thetaFunctional_of_thm1 p W hp_pos hp_sum hW_pos hW_sum hf_c4 hg_neg hbound

/-- **Theorem 1**: if `f : [0, ∞) → ℝ` is continuous and
convex on `[0, ∞)` with `f 1 = 0`, four times continuously differentiable on `(0, ∞)`, and
`g(x) = x^2 f''(x)` satisfies `g''(x) < 0` and
`g(x) + 2 (g'(x) - η_g)^2 / (-g''(x)) ≤ 2 η_g + (x - 1) ℓ_g` for all `x > 0` for some
constants `η_g > 0` and `ℓ_g ∈ ℝ`, then `IsSubadditiveFGenerator.{u} f`. -/
theorem mutualFInfo_subadditive_of_diff_cond {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf_c4 : ContDiffOn ℝ 4 f (Set.Ioi 0))
    (hg_neg : ∀ x > 0, deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t)) x < 0)
    (hbound : ∃ η_g > 0, ∃ ℓ_g : ℝ, ∀ x > 0,
      (x ^ 2 * deriv (deriv f) x) +
        2 * (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t) x - η_g) ^ 2 /
          (-deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t)) x) ≤
        2 * η_g + (x - 1) * ℓ_g) :
    IsSubadditiveFGenerator.{u} f := by
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
    hf_cvx.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  exact (isSubadditiveFGenerator_iff f).mpr ⟨hf_ioi, hf1, fun P _ X Y Z hX hY hZ hmk ↦
    mutualFInfoRV_subadditive_via_support hf_ioi
      (fun pX pY pZ pXY pXZ pYZ pXYZ ↦
        subadditive_fDiv_markov_continuousOn hf_ioi hf1 hf_cont
          (fun p W hp_pos hp_sum hW_pos hW_sum ↦
            concaveOn_thetaFunctional_of_thm1 p W hp_pos hp_sum hW_pos hW_sum hf_c4 hg_neg hbound)
          pX pY pZ pXY pXZ pYZ pXYZ)
      P X Y Z hX hY hZ hmk⟩

end Theorem1Bridge

end Papers.arxiv_2610_21231
