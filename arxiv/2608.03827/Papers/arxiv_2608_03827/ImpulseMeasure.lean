module

/- Source paper attribution (adapted work):
Title: Mechanical Implications of the Teleportation of Rigid Extended Bodies from the Perspective
of Classical Mechanics and Mathematics
Authors: Robledo Maks Miranda Sette (Roblêdo Mak's Miranda Sette)
Source: arXiv:2608.03827, https://arxiv.org/abs/2608.03827
Copyright: Copyright (c) 2026 Robledo Maks Miranda Sette
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.Distribution.PointSupport
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Papers.arxiv_2608_03827.PointKinematics

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Distributional Impulse Theorem, Bounded Variation, and Theorem 3.5 Erratum

This module formalizes Remark 3.4 (distributional first and second derivatives), Theorem 3.5
(Stieltjes vector-measure atom and regularized transition limit), and the explicit counterexample
to the unrestricted bounded-variation claim in Theorem 3.5 of Roblêdo Mak's Miranda Sette's paper
*Mechanical Implications of the Teleportation of Rigid Extended Bodies from the Perspective of
Classical Mechanics and Mathematics* (`arXiv:2608.03827`).

## Main declarations

- `Papers.arxiv_2608_03827.locallyIntegrableOn_of_isTeleportationTrajectory`: local integrability
  of position `γ` and velocity `deriv γ` on `I`.
- `Papers.arxiv_2608_03827.deriv_momentum_distribution_eq`,
  `Papers.arxiv_2608_03827.secondDeriv_distribution_eq`,
  `Papers.arxiv_2608_03827.deltaDeriv_one_apply_eq_zero_of_eventually_const`: distributional
  momentum derivative `D p = m a_reg + m Δv δ_{t₀}`, second derivative decomposition
  `m D²x = m a_reg + m Δv δ_{t₀} + m Δ δ'_{t₀}`, and zero net linear impulse of `δ'_{t₀}`.
- `Papers.arxiv_2608_03827.clampedMomentum`,
  `Papers.arxiv_2608_03827.boundedVariationOn_clampedMomentum`,
  `Papers.arxiv_2608_03827.locallyBoundedVariationOn_of_integrableOn_deriv_deriv`,
  `Papers.arxiv_2608_03827.vectorMeasure_clampedMomentum_singleton`,
  `Papers.arxiv_2608_03827.tendsto_regularizedImpulse`: Stieltjes vector-measure and regularized
  impulse characterizations `J = m Δv`.
- `Papers.arxiv_2608_03827.errataTraj`, `Papers.arxiv_2608_03827.teleportsAt_errataTraj`,
  `Papers.arxiv_2608_03827.not_boundedVariationOn_errataTraj`: counterexample showing that
  `IsTeleportationTrajectory` alone does not imply bounded variation of velocity on compact
  subintervals containing `t₀`.
- `Papers.arxiv_2608_03827.nontrivialTeleportationWitness`: joint intended-domain witness with
  nonzero teleportation displacement, nonzero impulse atom, and locally bounded variation.

## Source correspondence

Anchored to `Teleportation_RBEF.tex`:
- `\label{rem:exogenous}`: `locallyIntegrableOn_of_isTeleportationTrajectory`,
  `deriv_momentum_distribution_eq`, `secondDeriv_distribution_eq`,
  `deltaDeriv_one_apply_eq_zero_of_eventually_const`.
- `\label{thm:impulse}`: `clampedMomentum`, `boundedVariationOn_clampedMomentum`,
  `locallyBoundedVariationOn_of_integrableOn_deriv_deriv`,
  `vectorMeasure_clampedMomentum_singleton`, `tendsto_regularizedImpulse`.

## Formalization Notes

See `README.md#formalization-notes` for documentation of Theorem `\label{thm:impulse}`
(`Teleportation_RBEF.tex`, lines 392–415): `IsTeleportationTrajectory` alone does not force
`p = m \dot\gamma_P` to have bounded variation on compact subintervals containing `t₀`
(`Papers.arxiv_2608_03827.errataTraj`, `not_boundedVariationOn_errataTraj`).
-/

@[expose] public section

open Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped Distributions Topology ENNReal

namespace Papers.arxiv_2608_03827

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Local Integrability and Punctured Integration by Parts (Remark 3.4) -/

private lemma exists_Icc_subset_of_isCompact_subset_isOpen {I K : Set ℝ} {t₀ : ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ I) :
    ∃ a b, a ∈ I ∧ b ∈ I ∧ a < t₀ ∧ t₀ < b ∧ Icc a b ⊆ I ∧ K ⊆ Ioo a b := by
  let S : Set ℝ := K ∪ {t₀}
  have hS_cpt : IsCompact S := hK_cpt.union isCompact_singleton
  have hS_ne : S.Nonempty := ⟨t₀, Or.inr rfl⟩
  have hS_sub : S ⊆ I := union_subset hK_sub (singleton_subset_iff.mpr ht₀)
  let a₀ := sInf S
  let b₀ := sSup S
  have ha₀_mem : a₀ ∈ S := hS_cpt.isClosed.csInf_mem hS_ne hS_cpt.bddBelow
  have hb₀_mem : b₀ ∈ S := hS_cpt.isClosed.csSup_mem hS_ne hS_cpt.bddAbove
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hI_open a₀ (hS_sub ha₀_mem)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hI_open b₀ (hS_sub hb₀_mem)
  let a := a₀ - r₁ / 2
  let b := b₀ + r₂ / 2
  have ha_mem : a ∈ I := hball₁ <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, show a - a₀ = -(r₁ / 2) by ring, abs_neg, abs_of_pos (half_pos hr₁)]
    linarith
  have hb_mem : b ∈ I := hball₂ <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, show b - b₀ = r₂ / 2 by ring, abs_of_pos (half_pos hr₂)]
    linarith
  have ha_lt_a₀ : a < a₀ := by dsimp [a]; linarith
  have hb₀_lt_b : b₀ < b := by dsimp [b]; linarith
  have ha_lt_t₀ : a < t₀ := ha_lt_a₀.trans_le (csInf_le hS_cpt.bddBelow (Or.inr rfl))
  have ht₀_lt_b : t₀ < b := (le_csSup hS_cpt.bddAbove (Or.inr rfl)).trans_lt hb₀_lt_b
  have hIcc : Icc a b ⊆ I := hI_ord.out ha_mem hb_mem
  have hK_oo : K ⊆ Ioo a b := fun x hx ↦
    ⟨ha_lt_a₀.trans_le (csInf_le hS_cpt.bddBelow (Or.inl hx)),
     (le_csSup hS_cpt.bddAbove (Or.inl hx)).trans_lt hb₀_lt_b⟩
  exact ⟨a, b, ha_mem, hb_mem, ha_lt_t₀, ht₀_lt_b, hIcc, hK_oo⟩

private lemma continuousOn_update_left_Icc {a t₀ : ℝ} (hat : a < t₀)
    {f : ℝ → ℝ³} {l_left : ℝ³} (hcont : ContinuousOn f (Icc a t₀ \ {t₀}))
    (hlim_left : Tendsto f (𝓝[<] t₀) (𝓝 l_left)) :
    ContinuousOn (Function.update f t₀ l_left) (Icc a t₀) := by
  let g := Function.update f t₀ l_left
  intro t ht
  rcases eq_or_lt_of_le ht.2 with ht_eq | hlt
  · have hlt_g : Tendsto g (𝓝[<] t₀) (𝓝 l_left) := by
      refine hlim_left.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t₀)
      exact (Function.update_of_ne hs.ne l_left f).symm
    have hle : 𝓝[Ico a t₀] t₀ ≤ 𝓝[<] t₀ :=
      nhdsWithin_mono _ fun _ hs ↦ hs.2
    have h1 : Tendsto g (𝓝[Ico a t₀] t₀) (𝓝 l_left) := hlt_g.mono_left hle
    have h2 : Tendsto g (pure t₀) (𝓝 l_left) := by
      simpa [g] using tendsto_pure_nhds g t₀
    have hU : Icc a t₀ = Ico a t₀ ∪ {t₀} := by
      ext s; simp only [mem_union, mem_Icc, mem_Ico, mem_singleton_iff]
      exact ⟨fun hs ↦ (eq_or_lt_of_le hs.2).elim Or.inr fun h ↦ Or.inl ⟨hs.1, h⟩,
        fun h ↦ h.elim (fun hs ↦ ⟨hs.1, hs.2.le⟩) fun h ↦ by subst h; exact ⟨hat.le, le_rfl⟩⟩
    rw [ContinuousWithinAt, ht_eq, hU, nhdsWithin_union, tendsto_sup]
    simpa [g, nhdsWithin_singleton] using ⟨h1, h2⟩
  · have hmem : t ∈ Icc a t₀ \ {t₀} := ⟨ht, hlt.ne⟩
    have hnhd : Iio t₀ ∈ 𝓝 t := isOpen_Iio.mem_nhds hlt
    have heq : g =ᶠ[𝓝[Icc a t₀] t] f := by
      filter_upwards [nhdsWithin_le_nhds hnhd] with s (hs : s < t₀)
      exact Function.update_of_ne hs.ne l_left f
    have hmono : 𝓝[Icc a t₀ ∩ Iio t₀] t ≤ 𝓝[Icc a t₀ \ {t₀}] t :=
      nhdsWithin_mono _ fun s hs ↦ ⟨hs.1, hs.2.ne⟩
    have hle_eq : 𝓝[Icc a t₀] t = 𝓝[Icc a t₀ ∩ Iio t₀] t :=
      (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hnhd)).symm
    have hc : ContinuousWithinAt f (Icc a t₀) t :=
      (hcont.continuousWithinAt hmem).mono_left (hle_eq ▸ hmono)
    exact hc.congr_of_eventuallyEq heq (Function.update_of_ne hlt.ne l_left f)

private lemma continuousOn_update_right_Icc {t₀ b : ℝ} (htb : t₀ < b)
    {f : ℝ → ℝ³} {l_right : ℝ³} (hcont : ContinuousOn f (Icc t₀ b \ {t₀}))
    (hlim_right : Tendsto f (𝓝[>] t₀) (𝓝 l_right)) :
    ContinuousOn (Function.update f t₀ l_right) (Icc t₀ b) := by
  let g := Function.update f t₀ l_right
  intro t ht
  rcases eq_or_lt_of_le ht.1 with ht_eq | hgt
  · have hgt_g : Tendsto g (𝓝[>] t₀) (𝓝 l_right) := by
      refine hlim_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t₀ < s)
      exact (Function.update_of_ne hs.ne' l_right f).symm
    have hle : 𝓝[Ioc t₀ b] t₀ ≤ 𝓝[>] t₀ :=
      nhdsWithin_mono _ fun _ hs ↦ hs.1
    have h1 : Tendsto g (𝓝[Ioc t₀ b] t₀) (𝓝 l_right) := hgt_g.mono_left hle
    have h2 : Tendsto g (pure t₀) (𝓝 l_right) := by
      simpa [g] using tendsto_pure_nhds g t₀
    have hU : Icc t₀ b = Ioc t₀ b ∪ {t₀} := by
      ext s; simp only [mem_union, mem_Icc, mem_Ioc, mem_singleton_iff]
      exact ⟨fun hs ↦ (eq_or_lt_of_le hs.1).elim (fun h ↦ Or.inr h.symm) fun h ↦ Or.inl ⟨h, hs.2⟩,
        fun h ↦ h.elim (fun hs ↦ ⟨hs.1.le, hs.2⟩) fun h ↦ by subst h; exact ⟨le_rfl, htb.le⟩⟩
    rw [ContinuousWithinAt, ← ht_eq, hU, nhdsWithin_union, tendsto_sup]
    simpa [g, nhdsWithin_singleton] using ⟨h1, h2⟩
  · have hmem : t ∈ Icc t₀ b \ {t₀} := ⟨ht, hgt.ne'⟩
    have hnhd : Ioi t₀ ∈ 𝓝 t := isOpen_Ioi.mem_nhds hgt
    have heq : g =ᶠ[𝓝[Icc t₀ b] t] f := by
      filter_upwards [nhdsWithin_le_nhds hnhd] with s (hs : t₀ < s)
      exact Function.update_of_ne hs.ne' l_right f
    have hmono : 𝓝[Icc t₀ b ∩ Ioi t₀] t ≤ 𝓝[Icc t₀ b \ {t₀}] t :=
      nhdsWithin_mono _ fun s hs ↦ ⟨hs.1, hs.2.ne'⟩
    have hle_eq : 𝓝[Icc t₀ b] t = 𝓝[Icc t₀ b ∩ Ioi t₀] t :=
      (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hnhd)).symm
    have hc : ContinuousWithinAt f (Icc t₀ b) t :=
      (hcont.continuousWithinAt hmem).mono_left (hle_eq ▸ hmono)
    exact hc.congr_of_eventuallyEq heq (Function.update_of_ne hgt.ne' l_right f)

private lemma integrableOn_Icc_of_punctured_continuous {a t₀ b : ℝ} (hat : a < t₀) (htb : t₀ < b)
    {f : ℝ → ℝ³} {l_left l_right : ℝ³} (hcont : ContinuousOn f (Icc a b \ {t₀}))
    (hlim_left : Tendsto f (𝓝[<] t₀) (𝓝 l_left))
    (hlim_right : Tendsto f (𝓝[>] t₀) (𝓝 l_right)) :
    IntegrableOn f (Icc a b) volume := by
  have hc₁ : ContinuousOn (Function.update f t₀ l_left) (Icc a t₀) :=
    continuousOn_update_left_Icc hat
      (hcont.mono fun s hs ↦ ⟨⟨hs.1.1, hs.1.2.trans htb.le⟩, hs.2⟩) hlim_left
  have hc₂ : ContinuousOn (Function.update f t₀ l_right) (Icc t₀ b) :=
    continuousOn_update_right_Icc htb
      (hcont.mono fun s hs ↦ ⟨⟨hat.le.trans hs.1.1, hs.1.2⟩, hs.2⟩) hlim_right
  have hnull : ({t₀} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr Real.volume_singleton
  have hi₁ : IntegrableOn f (Icc a t₀) volume := by
    refine hc₁.integrableOn_Icc.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hnull] with s hs
    exact Function.update_of_ne hs l_left f
  have hi₂ : IntegrableOn f (Icc t₀ b) volume := by
    refine hc₂.integrableOn_Icc.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hnull] with s hs
    exact Function.update_of_ne hs l_right f
  rw [← Icc_union_Icc_eq_Icc hat.le htb.le]
  exact hi₁.union hi₂

/-- Both `γ` and `deriv γ` are locally integrable on `I` for any teleportation trajectory. -/
theorem locallyIntegrableOn_of_isTeleportationTrajectory
    {I : Set ℝ} {t₀ : ℝ} {γ : ℝ → ℝ³} (hγ : IsTeleportationTrajectory I t₀ γ) :
    LocallyIntegrableOn γ I volume ∧ LocallyIntegrableOn (deriv γ) I volume := by
  have ⟨hI_open, hI_ord, ht₀, hcd, _, _, _, _⟩ := hγ
  have hopen : IsOpen (I \ {t₀}) := hI_open.sdiff isClosed_singleton
  have hc_γ : ContinuousOn γ (I \ {t₀}) := hcd.continuousOn
  have hc_v : ContinuousOn (deriv γ) (I \ {t₀}) :=
    hcd.continuousOn_deriv_of_isOpen hopen (by norm_num)
  rw [locallyIntegrableOn_iff hI_open.isLocallyClosed,
    locallyIntegrableOn_iff hI_open.isLocallyClosed]
  refine ⟨fun K hK_sub hK_cpt ↦ ?_, fun K hK_sub hK_cpt ↦ ?_⟩
  · obtain ⟨a, b, _, _, hat, htb, hIcc, hK_oo⟩ :=
      exists_Icc_subset_of_isCompact_subset_isOpen hI_open hI_ord ht₀ hK_cpt hK_sub
    have hi := integrableOn_Icc_of_punctured_continuous hat htb
      (hc_γ.mono fun t ht ↦ ⟨hIcc ht.1, ht.2⟩) (tendsto_leftPosLim hγ) (tendsto_rightPosLim hγ)
    exact hi.mono_set (hK_oo.trans Ioo_subset_Icc_self)
  · obtain ⟨a, b, _, _, hat, htb, hIcc, hK_oo⟩ :=
      exists_Icc_subset_of_isCompact_subset_isOpen hI_open hI_ord ht₀ hK_cpt hK_sub
    have hi := integrableOn_Icc_of_punctured_continuous hat htb
      (hc_v.mono fun t ht ↦ ⟨hIcc ht.1, ht.2⟩) (tendsto_leftVelLim hγ) (tendsto_rightVelLim hγ)
    exact hi.mono_set (hK_oo.trans Ioo_subset_Icc_self)

private lemma integral_deriv_smul_punctured {a t₀ b : ℝ} (hat : a < t₀) (htb : t₀ < b)
    {f f' : ℝ → ℝ³} {l_left l_right : ℝ³} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t) (hφ'_cont : ContinuousOn φ' (Icc a b))
    (hφ_a : φ a = 0) (hφ_b : φ b = 0)
    (hf_cont : ContinuousOn f (Icc a b \ {t₀}))
    (hf_deriv : ∀ t ∈ Ioo a t₀ ∪ Ioo t₀ b, HasDerivAt f (f' t) t)
    (hlim_left : Tendsto f (𝓝[<] t₀) (𝓝 l_left))
    (hlim_right : Tendsto f (𝓝[>] t₀) (𝓝 l_right))
    (hf_int : IntervalIntegrable f volume a b) (hf'_int : IntervalIntegrable f' volume a b) :
    ∫ t in a..b, φ' t • f t = -(φ t₀ • (l_right - l_left)) - ∫ t in a..b, φ t • f' t := by
  have hφ_cont : ContinuousOn φ (Icc a b) := fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  let f_left := Function.update f t₀ l_left
  let f_right := Function.update f t₀ l_right
  have hf_left_cont : ContinuousOn f_left (Icc a t₀) :=
    continuousOn_update_left_Icc hat (hf_cont.mono fun s hs ↦
      ⟨⟨hs.1.1, hs.1.2.trans htb.le⟩, hs.2⟩) hlim_left
  have hf_right_cont : ContinuousOn f_right (Icc t₀ b) :=
    continuousOn_update_right_Icc htb (hf_cont.mono fun s hs ↦
      ⟨⟨hat.le.trans hs.1.1, hs.1.2⟩, hs.2⟩) hlim_right
  have hg₁_cont : ContinuousOn (fun t ↦ φ t • f_left t) (Icc a t₀) :=
    (hφ_cont.mono (Icc_subset_Icc_right htb.le)).smul hf_left_cont
  have hg₂_cont : ContinuousOn (fun t ↦ φ t • f_right t) (Icc t₀ b) :=
    (hφ_cont.mono (Icc_subset_Icc_left hat.le)).smul hf_right_cont
  have hg₁_deriv : ∀ t ∈ Ioo a t₀,
      HasDerivAt (fun s ↦ φ s • f_left s) (φ' t • f t + φ t • f' t) t := by
    intro t ht
    have hnhd : Iio t₀ ∈ 𝓝 t := isOpen_Iio.mem_nhds ht.2
    have hf_eq : f_left =ᶠ[𝓝 t] f := Filter.eventually_of_mem hnhd fun s (hs : s < t₀) ↦
      Function.update_of_ne hs.ne l_left f
    have hd_f : HasDerivAt f_left (f' t) t :=
      (hf_deriv t (Or.inl ht)).congr_of_eventuallyEq hf_eq
    have hd_φ := hφ t ⟨ht.1.le, ht.2.le.trans htb.le⟩
    convert hd_φ.smul hd_f using 1
    simp [f_left, Function.update_of_ne ht.2.ne l_left f, add_comm]
  have hg₂_deriv : ∀ t ∈ Ioo t₀ b,
      HasDerivAt (fun s ↦ φ s • f_right s) (φ' t • f t + φ t • f' t) t := by
    intro t ht
    have hnhd : Ioi t₀ ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht.1
    have hf_eq : f_right =ᶠ[𝓝 t] f := Filter.eventually_of_mem hnhd fun s (hs : t₀ < s) ↦
      Function.update_of_ne hs.ne' l_right f
    have hd_f : HasDerivAt f_right (f' t) t :=
      (hf_deriv t (Or.inr ht)).congr_of_eventuallyEq hf_eq
    have hd_φ := hφ t ⟨hat.le.trans ht.1.le, ht.2.le⟩
    convert hd_φ.smul hd_f using 1
    simp [f_right, Function.update_of_ne ht.1.ne' l_right f, add_comm]
  have hab : a ≤ b := hat.le.trans htb.le
  have h1 : IntervalIntegrable (fun t ↦ φ' t • f t) volume a b :=
    hf_int.continuousOn_smul (uIcc_of_le hab ▸ hφ'_cont)
  have h2 : IntervalIntegrable (fun t ↦ φ t • f' t) volume a b :=
    hf'_int.continuousOn_smul (uIcc_of_le hab ▸ hφ_cont)
  have hint_sum : IntervalIntegrable (fun t ↦ φ' t • f t + φ t • f' t) volume a b := h1.add h2
  have ht₀_uIcc : t₀ ∈ uIcc a b := mem_uIcc.mpr (Or.inl ⟨hat.le, htb.le⟩)
  have hint₁ : IntervalIntegrable (fun t ↦ φ' t • f t + φ t • f' t) volume a t₀ :=
    hint_sum.mono_set (uIcc_subset_uIcc left_mem_uIcc ht₀_uIcc)
  have hint₂ : IntervalIntegrable (fun t ↦ φ' t • f t + φ t • f' t) volume t₀ b :=
    hint_sum.mono_set (uIcc_subset_uIcc ht₀_uIcc right_mem_uIcc)
  have hI₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat.le hg₁_cont hg₁_deriv hint₁
  have hI₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htb.le hg₂_cont hg₂_deriv hint₂
  have hcomb : ∫ t in a..b, (φ' t • f t + φ t • f' t) = -(φ t₀ • (l_right - l_left)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂, hI₁, hI₂]
    simp only [f_left, f_right, Function.update_self, hφ_a, hφ_b, zero_smul, sub_zero,
      zero_sub, smul_sub]
    abel
  rw [intervalIntegral.integral_add h1 h2] at hcomb
  exact eq_sub_of_add_eq hcomb

/-- Distributional first derivative of momentum `D p = m a_reg + m Δv δ_{t₀}`. -/
theorem deriv_momentum_distribution_eq {I : Set ℝ} {t₀ m : ℝ} {γ : ℝ → ℝ³}
    (Ω : Opens ℝ) (hΩ : (Ω : Set ℝ) = I)
    (hγ : IsTeleportationTrajectory I t₀ γ)
    (ha_loc : LocallyIntegrableOn (deriv (deriv γ)) I volume) :
    ∂_{(1 : ℝ)} (Distribution.ofFun Ω (fun t ↦ m • deriv γ t) volume ⊤) =
      Distribution.ofFun Ω (fun t ↦ m • deriv (deriv γ) t) volume ⊤ +
        Distribution.deltaDerivSMul t₀ 0 (m • velJump γ t₀) := by
  ext φ
  have ⟨hI_open, hI_ord, ht₀, hcd, _, _, _, _⟩ := hγ
  have hv_loc : LocallyIntegrableOn (deriv γ) I volume :=
    (locallyIntegrableOn_of_isTeleportationTrajectory hγ).2
  have hmv_loc : LocallyIntegrableOn (fun t ↦ m • deriv γ t) I volume := hv_loc.smul m
  have hma_loc : LocallyIntegrableOn (fun t ↦ m • deriv (deriv γ) t) I volume := ha_loc.smul m
  have hts : tsupport (φ : ℝ → ℝ) ⊆ I := hΩ ▸ φ.tsupport_subset
  obtain ⟨a, b, _, _, hat, htb, hIcc, hK_oo⟩ :=
    exists_Icc_subset_of_isCompact_subset_isOpen hI_open hI_ord ht₀ φ.hasCompactSupport hts
  have hφ_a : φ a = 0 := image_eq_zero_of_notMem_tsupport fun ha ↦ (hK_oo ha).1.false
  have hφ_b : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hb ↦ (hK_oo hb).2.false
  have hsupp_ab : ∀ x ∉ Ioo a b, φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hk ↦ hx (hK_oo hk)
  have hsupp_d_ab : ∀ x ∉ Ioo a b, deriv (φ : ℝ → ℝ) x = 0 := fun x hx ↦ by
    have hx' : x ∉ tsupport (∂_{(1 : ℝ)} φ : 𝓓(Ω, ℝ)) := fun h ↦
      hx (hK_oo (TestFunction.tsupport_lineDerivOp_subset φ 1 h))
    have h0 := image_eq_zero_of_notMem_tsupport hx'
    rwa [← TestFunction.lineDerivOp_one_apply_eq_deriv]
  have hLHS : ∂_{(1 : ℝ)} (Distribution.ofFun Ω (fun t ↦ m • deriv γ t) volume ⊤) φ =
      - ∫ t in a..b, deriv (φ : ℝ → ℝ) t • (m • deriv γ t) := by
    rw [Distribution.lineDerivOp_apply_apply, map_neg,
      Distribution.ofFun_apply (hΩ ▸ hmv_loc), neg_inj]
    have hcoe : (⇑(∂_{(1 : ℝ)} φ : 𝓓(Ω, ℝ))) = deriv (φ : ℝ → ℝ) :=
      funext (TestFunction.lineDerivOp_one_apply_eq_deriv φ)
    rw [hcoe]
    have hsupp : Function.support (fun t ↦ deriv (φ : ℝ → ℝ) t • (m • deriv γ t)) ⊆ Ioc a b :=
      fun t ht ↦ Ioo_subset_Ioc_self <| by_contra fun hnot ↦
        ht (by dsimp only; rw [hsupp_d_ab t hnot, zero_smul])
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  have hopen : IsOpen (I \ {t₀}) := hI_open.sdiff isClosed_singleton
  have hc_v : ContinuousOn (deriv γ) (I \ {t₀}) :=
    hcd.continuousOn_deriv_of_isOpen hopen (by norm_num)
  have hd_v : ∀ t ∈ Ioo a t₀ ∪ Ioo t₀ b, HasDerivAt (deriv γ) (deriv (deriv γ) t) t := by
    intro t ht
    have ht_mem : t ∈ I \ {t₀} := by
      rcases ht with h1 | h2
      · exact ⟨hIcc ⟨h1.1.le, h1.2.le.trans htb.le⟩, h1.2.ne⟩
      · exact ⟨hIcc ⟨hat.le.trans h2.1.le, h2.2.le⟩, h2.1.ne'⟩
    have hcd1 : ContDiffAt ℝ 1 (deriv γ) t :=
      (hcd.deriv_of_isOpen hopen (m := 1) le_rfl).contDiffAt (hopen.mem_nhds ht_mem)
    exact (hcd1.differentiableAt one_ne_zero).hasDerivAt
  have hv_int : IntervalIntegrable (deriv γ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hat.le.trans htb.le)]
    exact hv_loc.integrableOn_compact_subset hIcc isCompact_Icc
  have ha_int : IntervalIntegrable (deriv (deriv γ)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hat.le.trans htb.le)]
    exact ha_loc.integrableOn_compact_subset hIcc isCompact_Icc
  have hφ_deriv : ∀ t ∈ Icc a b, HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) t) t := fun t _ ↦
    (φ.contDiff.differentiable (by simp) t).hasDerivAt
  have hφ'_cont : ContinuousOn (deriv (φ : ℝ → ℝ)) (Icc a b) :=
    (φ.contDiff.continuous_deriv (by simp)).continuousOn
  have hibp := integral_deriv_smul_punctured hat htb hφ_deriv hφ'_cont hφ_a hφ_b
    (hc_v.mono fun t ht ↦ ⟨hIcc ht.1, ht.2⟩) hd_v (tendsto_leftVelLim hγ)
    (tendsto_rightVelLim hγ) hv_int ha_int
  have hibp_m : ∫ t in a..b, deriv (φ : ℝ → ℝ) t • (m • deriv γ t) =
      -(φ t₀ • (m • velJump γ t₀)) - ∫ t in a..b, φ t • (m • deriv (deriv γ) t) := by
    have hL : (fun t ↦ deriv (φ : ℝ → ℝ) t • (m • deriv γ t)) =
        fun t ↦ m • (deriv (φ : ℝ → ℝ) t • deriv γ t) := by
      ext t; rw [smul_comm]
    have hR : (fun t ↦ φ t • (m • deriv (deriv γ) t)) =
        fun t ↦ m • (φ t • deriv (deriv γ) t) := by
      ext t; rw [smul_comm]
    rw [hL, hR, intervalIntegral.integral_smul, intervalIntegral.integral_smul, hibp, velJump_def]
    simp [smul_sub, smul_comm (φ t₀) m]
  have hRHS_reg : Distribution.ofFun Ω (fun t ↦ m • deriv (deriv γ) t) volume ⊤ φ =
      ∫ t in a..b, φ t • (m • deriv (deriv γ) t) := by
    rw [Distribution.ofFun_apply (hΩ ▸ hma_loc)]
    have hsupp : Function.support (fun t ↦ φ t • (m • deriv (deriv γ) t)) ⊆ Ioc a b :=
      fun t ht ↦ Ioo_subset_Ioc_self <| by_contra fun hnot ↦
        ht (by dsimp only; rw [hsupp_ab t hnot, zero_smul])
    exact (intervalIntegral.integral_eq_integral_of_support_subset hsupp).symm
  rw [hLHS, hibp_m, add_apply, hRHS_reg, Distribution.deltaDerivSMul_apply]
  simp [add_comm]

/-- Distributional second derivative decomposition:
`m D²x = m a_reg + m Δv δ_{t₀} + m Δ δ'_{t₀}`. -/
theorem secondDeriv_distribution_eq {I : Set ℝ} {t₀ m : ℝ} {γ : ℝ → ℝ³}
    (Ω : Opens ℝ) (hΩ : (Ω : Set ℝ) = I)
    (hγ : IsTeleportationTrajectory I t₀ γ)
    (ha_loc : LocallyIntegrableOn (deriv (deriv γ)) I volume) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (Distribution.ofFun Ω (fun t ↦ m • γ t) volume ⊤)) =
      Distribution.ofFun Ω (fun t ↦ m • deriv (deriv γ) t) volume ⊤ +
        Distribution.deltaDerivSMul t₀ 0 (m • velJump γ t₀) +
        Distribution.deltaDerivSMul t₀ 1 (m • posJump γ t₀) := by
  have hfirst : ∂_{(1 : ℝ)} (Distribution.ofFun Ω (fun t ↦ m • γ t) volume ⊤) =
      Distribution.ofFun Ω (fun t ↦ m • deriv γ t) volume ⊤ +
        Distribution.deltaDerivSMul t₀ 0 (m • posJump γ t₀) := by
    ext φ
    have ⟨hI_open, hI_ord, ht₀, hcd, _, _, _, _⟩ := hγ
    have hγ_loc : LocallyIntegrableOn γ I volume :=
      (locallyIntegrableOn_of_isTeleportationTrajectory hγ).1
    have hv_loc : LocallyIntegrableOn (deriv γ) I volume :=
      (locallyIntegrableOn_of_isTeleportationTrajectory hγ).2
    have hmγ_loc : LocallyIntegrableOn (fun t ↦ m • γ t) I volume := hγ_loc.smul m
    have hmv_loc : LocallyIntegrableOn (fun t ↦ m • deriv γ t) I volume := hv_loc.smul m
    have hts : tsupport (φ : ℝ → ℝ) ⊆ I := hΩ ▸ φ.tsupport_subset
    obtain ⟨a, b, _, _, hat, htb, hIcc, hK_oo⟩ :=
      exists_Icc_subset_of_isCompact_subset_isOpen hI_open hI_ord ht₀ φ.hasCompactSupport hts
    have hφ_a : φ a = 0 := image_eq_zero_of_notMem_tsupport fun ha ↦ (hK_oo ha).1.false
    have hφ_b : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hb ↦ (hK_oo hb).2.false
    have hsupp_ab : ∀ x ∉ Ioo a b, φ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hk ↦ hx (hK_oo hk)
    have hsupp_d_ab : ∀ x ∉ Ioo a b, deriv (φ : ℝ → ℝ) x = 0 := fun x hx ↦ by
      have hx' : x ∉ tsupport (∂_{(1 : ℝ)} φ : 𝓓(Ω, ℝ)) := fun h ↦
        hx (hK_oo (TestFunction.tsupport_lineDerivOp_subset φ 1 h))
      have h0 := image_eq_zero_of_notMem_tsupport hx'
      rwa [← TestFunction.lineDerivOp_one_apply_eq_deriv]
    have hLHS : ∂_{(1 : ℝ)} (Distribution.ofFun Ω (fun t ↦ m • γ t) volume ⊤) φ =
        - ∫ t in a..b, deriv (φ : ℝ → ℝ) t • (m • γ t) := by
      rw [Distribution.lineDerivOp_apply_apply, map_neg,
        Distribution.ofFun_apply (hΩ ▸ hmγ_loc), neg_inj]
      have hcoe : (⇑(∂_{(1 : ℝ)} φ : 𝓓(Ω, ℝ))) = deriv (φ : ℝ → ℝ) :=
        funext (TestFunction.lineDerivOp_one_apply_eq_deriv φ)
      rw [hcoe]
      have hsupp : Function.support (fun t ↦ deriv (φ : ℝ → ℝ) t • (m • γ t)) ⊆ Ioc a b :=
        fun t ht ↦ Ioo_subset_Ioc_self <| by_contra fun hnot ↦
          ht (by dsimp only; rw [hsupp_d_ab t hnot, zero_smul])
      rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
    have hopen : IsOpen (I \ {t₀}) := hI_open.sdiff isClosed_singleton
    have hd_γ : ∀ t ∈ Ioo a t₀ ∪ Ioo t₀ b, HasDerivAt γ (deriv γ t) t := by
      intro t ht
      have ht_mem : t ∈ I \ {t₀} := by
        rcases ht with h1 | h2
        · exact ⟨hIcc ⟨h1.1.le, h1.2.le.trans htb.le⟩, h1.2.ne⟩
        · exact ⟨hIcc ⟨hat.le.trans h2.1.le, h2.2.le⟩, h2.1.ne'⟩
      exact ((hcd.contDiffAt (hopen.mem_nhds ht_mem)).differentiableAt (by simp)).hasDerivAt
    have hγ_int : IntervalIntegrable γ volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hat.le.trans htb.le)]
      exact hγ_loc.integrableOn_compact_subset hIcc isCompact_Icc
    have hv_int : IntervalIntegrable (deriv γ) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hat.le.trans htb.le)]
      exact hv_loc.integrableOn_compact_subset hIcc isCompact_Icc
    have hφ_deriv : ∀ t ∈ Icc a b, HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) t) t := fun t _ ↦
      (φ.contDiff.differentiable (by simp) t).hasDerivAt
    have hφ'_cont : ContinuousOn (deriv (φ : ℝ → ℝ)) (Icc a b) :=
      (φ.contDiff.continuous_deriv (by simp)).continuousOn
    have hibp := integral_deriv_smul_punctured hat htb hφ_deriv hφ'_cont hφ_a hφ_b
      (hcd.continuousOn.mono fun t ht ↦ ⟨hIcc ht.1, ht.2⟩) hd_γ (tendsto_leftPosLim hγ)
      (tendsto_rightPosLim hγ) hγ_int hv_int
    have hibp_m : ∫ t in a..b, deriv (φ : ℝ → ℝ) t • (m • γ t) =
        -(φ t₀ • (m • posJump γ t₀)) - ∫ t in a..b, φ t • (m • deriv γ t) := by
      have hL : (fun t ↦ deriv (φ : ℝ → ℝ) t • (m • γ t)) =
          fun t ↦ m • (deriv (φ : ℝ → ℝ) t • γ t) := by ext t; rw [smul_comm]
      have hR : (fun t ↦ φ t • (m • deriv γ t)) =
          fun t ↦ m • (φ t • deriv γ t) := by ext t; rw [smul_comm]
      rw [hL, hR, intervalIntegral.integral_smul, intervalIntegral.integral_smul, hibp, posJump_def]
      simp [smul_sub, smul_comm (φ t₀) m]
    have hRHS_reg : Distribution.ofFun Ω (fun t ↦ m • deriv γ t) volume ⊤ φ =
        ∫ t in a..b, φ t • (m • deriv γ t) := by
      rw [Distribution.ofFun_apply (hΩ ▸ hmv_loc)]
      have hsupp : Function.support (fun t ↦ φ t • (m • deriv γ t)) ⊆ Ioc a b :=
        fun t ht ↦ Ioo_subset_Ioc_self <| by_contra fun hnot ↦
          ht (by dsimp only; rw [hsupp_ab t hnot, zero_smul])
      exact (intervalIntegral.integral_eq_integral_of_support_subset hsupp).symm
    rw [hLHS, hibp_m, add_apply, hRHS_reg, Distribution.deltaDerivSMul_apply]
    simp [add_comm]
  rw [hfirst, LineDeriv.lineDerivOp_add, deriv_momentum_distribution_eq Ω hΩ hγ ha_loc]
  congr 1
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.deltaDerivSMul_apply,
    Distribution.deltaDerivSMul_apply]
  have hcoe : (⇑(∂_{(1 : ℝ)} φ : 𝓓(Ω, ℝ))) = deriv (φ : ℝ → ℝ) :=
    funext (TestFunction.lineDerivOp_one_apply_eq_deriv φ)
  simp [hcoe, iteratedDeriv_zero, iteratedDeriv_one]

/-- The distributional derivative `δ'_{t₀}` delivers zero net linear impulse when paired against
any test function constant near `t₀` (`\label{rem:exogenous}`, `∫ δ'_{t₀} = 0`). -/
theorem deltaDeriv_one_apply_eq_zero_of_eventually_const {Ω : Opens ℝ} {t₀ c : ℝ}
    {φ : 𝓓(Ω, ℝ)} (hφ : (φ : ℝ → ℝ) =ᶠ[𝓝 t₀] fun _ ↦ c) :
    Distribution.deltaDeriv t₀ 1 φ = 0 := by
  rw [Distribution.deltaDeriv_apply, iteratedDeriv_one, hφ.deriv_eq, deriv_const', mul_zero]

/-! ### Bounded-Variation Momentum, Vector-Measure Atom, and Regularized Impulse (Theorem 3.5) -/

/-- Momentum `m • deriv γ` on `[a, b] \ {t₀}`, assigned its left limit `m • leftVelLim γ t₀` at
`t₀` and clamped continuously outside `[a, b]`. -/
def clampedMomentum (m : ℝ) (γ : ℝ → ℝ³) (a b t₀ t : ℝ) : ℝ³ :=
  let v := Function.update (deriv γ) t₀ (leftVelLim γ t₀)
  linearMomentum m (v (a ⊔ (b ⊓ t)))

theorem clampedMomentum_def (m : ℝ) (γ : ℝ → ℝ³) (a b t₀ t : ℝ) :
    clampedMomentum m γ a b t₀ t =
      linearMomentum m (Function.update (deriv γ) t₀ (leftVelLim γ t₀) (a ⊔ (b ⊓ t))) := rfl

/-- If `Function.update (deriv γ) t₀ (leftVelLim γ t₀)` has locally bounded variation on `I`,
then `clampedMomentum m γ a b t₀` has bounded variation on `ℝ`. -/
theorem boundedVariationOn_clampedMomentum {I : Set ℝ} {t₀ a b m : ℝ} {γ : ℝ → ℝ³}
    (hγ : IsTeleportationTrajectory I t₀ γ) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hbv : LocallyBoundedVariationOn (Function.update (deriv γ) t₀ (leftVelLim γ t₀)) I) :
    BoundedVariationOn (clampedMomentum m γ a b t₀) Set.univ := by
  let v := Function.update (deriv γ) t₀ (leftVelLim γ t₀)
  let φ : ℝ → ℝ := fun t ↦ a ⊔ (b ⊓ t)
  have hφ_mono : Monotone φ := fun _ _ h ↦ sup_le_sup_left (inf_le_inf_left _ h) _
  have hmaps : MapsTo φ univ (I ∩ Icc a b) := fun t _ ↦
    ⟨hγ.2.1.out ha hb ⟨le_sup_left, sup_le hab inf_le_left⟩,
      ⟨le_sup_left, sup_le hab inf_le_left⟩⟩
  have hbv_ab : BoundedVariationOn v (I ∩ Icc a b) := hbv a b ha hb
  have hbv_comp : BoundedVariationOn (v ∘ φ) Set.univ :=
    ne_top_of_le_ne_top hbv_ab (eVariationOn.comp_le_of_monotoneOn v φ (hφ_mono.monotoneOn _) hmaps)
  have hconst : BoundedVariationOn (fun _ : ℝ ↦ m) Set.univ :=
    ne_top_of_le_ne_top (b := 0) (by simp) (iSup_le fun _ ↦ by simp)
  exact hconst.smul hbv_comp

private lemma norm_sub_le_integral_of_Icc_left {c t₀ : ℝ}
    {v a : ℝ → ℝ³} {v_left : ℝ³}
    (hcont_left : ContinuousOn (Function.update v t₀ v_left) (Icc c t₀))
    (hdiff : ∀ t ∈ Ioo c t₀, HasDerivAt v (a t) t)
    (ha_int : IntervalIntegrable (fun t ↦ ‖a t‖) volume c t₀)
    {p q : ℝ} (hp : p ∈ Icc c t₀) (hq : q ∈ Icc c t₀) (hpq : p ≤ q) :
    ‖Function.update v t₀ v_left q - Function.update v t₀ v_left p‖ ≤ ∫ t in p..q, ‖a t‖ := by
  let w := Function.update v t₀ v_left
  have hc_pq : ContinuousOn w (Icc p q) := hcont_left.mono (Icc_subset_Icc hp.1 hq.2)
  have hdiff_w : ∀ t ∈ Ioo p q, HasDerivAt w (a t) t := fun t ht ↦ by
    have hlt : t < t₀ := ht.2.trans_le hq.2
    have heq : w =ᶠ[𝓝 t] v := Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt)
      fun s (hs : s < t₀) ↦ Function.update_of_ne hs.ne v_left v
    exact (hdiff t ⟨hp.1.trans_lt ht.1, hlt⟩).congr_of_eventuallyEq heq
  have hd_pq : DifferentiableOn ℝ w (Ioo p q) := fun t ht ↦
    (hdiff_w t ht).differentiableAt.differentiableWithinAt
  have hbound : ∀ᵐ t, t ∈ Ioo p q → ‖deriv w t‖ ≤ ‖a t‖ := Eventually.of_forall fun t ht ↦ by
    rw [(hdiff_w t ht).deriv]
  have hint_pq : IntervalIntegrable (fun t ↦ ‖a t‖) volume p q :=
    ha_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hp)) (mem_uIcc.mpr (Or.inl hq)))
  exact norm_sub_le_integral_of_norm_deriv_le_of_le hpq hc_pq hd_pq hbound hint_pq

private lemma norm_sub_le_integral_of_Icc_right {t₀ d : ℝ}
    {v a : ℝ → ℝ³} {v_right : ℝ³}
    (hcont_right : ContinuousOn (Function.update v t₀ v_right) (Icc t₀ d))
    (hdiff : ∀ t ∈ Ioo t₀ d, HasDerivAt v (a t) t)
    (ha_int : IntervalIntegrable (fun t ↦ ‖a t‖) volume t₀ d)
    {p q : ℝ} (hp : p ∈ Icc t₀ d) (hq : q ∈ Icc t₀ d) (hpq : p ≤ q) :
    ‖Function.update v t₀ v_right q - Function.update v t₀ v_right p‖ ≤ ∫ t in p..q, ‖a t‖ := by
  let w := Function.update v t₀ v_right
  have hc_pq : ContinuousOn w (Icc p q) := hcont_right.mono (Icc_subset_Icc hp.1 hq.2)
  have hdiff_w : ∀ t ∈ Ioo p q, HasDerivAt w (a t) t := fun t ht ↦ by
    have hgt : t₀ < t := hp.1.trans_lt ht.1
    have heq : w =ᶠ[𝓝 t] v := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt)
      fun s (hs : t₀ < s) ↦ Function.update_of_ne hs.ne' v_right v
    exact (hdiff t ⟨hgt, ht.2.trans_le hq.2⟩).congr_of_eventuallyEq heq
  have hd_pq : DifferentiableOn ℝ w (Ioo p q) := fun t ht ↦
    (hdiff_w t ht).differentiableAt.differentiableWithinAt
  have hbound : ∀ᵐ t, t ∈ Ioo p q → ‖deriv w t‖ ≤ ‖a t‖ := Eventually.of_forall fun t ht ↦ by
    rw [(hdiff_w t ht).deriv]
  have hint_pq : IntervalIntegrable (fun t ↦ ‖a t‖) volume p q :=
    ha_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hp)) (mem_uIcc.mpr (Or.inl hq)))
  exact norm_sub_le_integral_of_norm_deriv_le_of_le hpq hc_pq hd_pq hbound hint_pq

/-- Sufficient criterion for Theorem 3.5: if `deriv (deriv γ)` is integrable on every compact
subinterval of `I`, then `Function.update (deriv γ) t₀ (leftVelLim γ t₀)` has locally bounded
variation on `I`. -/
theorem locallyBoundedVariationOn_of_integrableOn_deriv_deriv
    {I : Set ℝ} {t₀ : ℝ} {γ : ℝ → ℝ³} (hγ : IsTeleportationTrajectory I t₀ γ)
    (ha_int : ∀ c d, c ∈ I → d ∈ I → c ≤ d → IntegrableOn (deriv (deriv γ)) (Icc c d) volume) :
    LocallyBoundedVariationOn (Function.update (deriv γ) t₀ (leftVelLim γ t₀)) I := by
  have ⟨hI_open, hI_ord, _, hcd, _, _, _, _⟩ := hγ
  have hopen : IsOpen (I \ {t₀}) := hI_open.sdiff isClosed_singleton
  have hc_v : ContinuousOn (deriv γ) (I \ {t₀}) :=
    hcd.continuousOn_deriv_of_isOpen hopen (by norm_num)
  have hd_v : ∀ t ∈ I \ {t₀}, HasDerivAt (deriv γ) (deriv (deriv γ) t) t := fun t ht ↦
    (((hcd.deriv_of_isOpen hopen (m := 1) le_rfl).contDiffAt
      (hopen.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  intro c d hc hd
  rcases le_or_gt c d with hcd_le | hcd_gt
  swap
  · have hsub : (I ∩ Icc c d).Subsingleton := fun x hx y hy ↦ by
      exfalso; exact hcd_gt.not_ge (hx.2.1.trans hx.2.2)
    exact BoundedVariationOn.of_subsingleton hsub
  have hIcc : Icc c d ⊆ I := hI_ord.out hc hd
  let w := Function.update (deriv γ) t₀ (leftVelLim γ t₀)
  let w_right := Function.update (deriv γ) t₀ (rightVelLim γ t₀)
  have ha_norm_int : IntervalIntegrable (fun t ↦ ‖deriv (deriv γ) t‖) volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd_le]
    exact (ha_int c d hc hd hcd_le).norm
  have hstep : ∀ x y, x ∈ Icc c d → y ∈ Icc c d → x ≤ y →
      ‖w y - w x‖ ≤ (if x ≤ t₀ ∧ t₀ < y then ‖velJump γ t₀‖ else 0) +
        ∫ t in x..y, ‖deriv (deriv γ) t‖ := by
    intro x y hx hy hxy
    by_cases ht_in : t₀ ∈ Icc c d
    · have hc_left : ContinuousOn w (Icc c t₀) := by
        rcases eq_or_lt_of_le ht_in.1 with hct | hct
        · subst hct; simp [continuousOn_singleton]
        · exact continuousOn_update_left_Icc hct
            (hc_v.mono fun s hs ↦ ⟨hIcc ⟨hs.1.1, hs.1.2.trans ht_in.2⟩, hs.2⟩)
            (tendsto_leftVelLim hγ)
      have hc_right : ContinuousOn w_right (Icc t₀ d) := by
        rcases eq_or_lt_of_le ht_in.2 with htd | htd
        · subst htd; simp [continuousOn_singleton]
        · exact continuousOn_update_right_Icc htd
            (hc_v.mono fun s hs ↦ ⟨hIcc ⟨ht_in.1.trans hs.1.1, hs.1.2⟩, hs.2⟩)
            (tendsto_rightVelLim hγ)
      have ht_mem_uIcc : t₀ ∈ uIcc c d := mem_uIcc.mpr (Or.inl ht_in)
      have ha_left : IntervalIntegrable (fun t ↦ ‖deriv (deriv γ) t‖) volume c t₀ :=
        ha_norm_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_mem_uIcc)
      have ha_right : IntervalIntegrable (fun t ↦ ‖deriv (deriv γ) t‖) volume t₀ d :=
        ha_norm_int.mono_set (uIcc_subset_uIcc ht_mem_uIcc right_mem_uIcc)
      have hd_left : ∀ t ∈ Ioo c t₀, HasDerivAt (deriv γ) (deriv (deriv γ) t) t := fun t ht ↦
        hd_v t ⟨hIcc ⟨ht.1.le, ht.2.le.trans ht_in.2⟩, ht.2.ne⟩
      have hd_right : ∀ t ∈ Ioo t₀ d, HasDerivAt (deriv γ) (deriv (deriv γ) t) t := fun t ht ↦
        hd_v t ⟨hIcc ⟨ht_in.1.trans ht.1.le, ht.2.le⟩, ht.1.ne'⟩
      rcases le_or_gt y t₀ with hyt | hty
      · have hnot : ¬ (x ≤ t₀ ∧ t₀ < y) := fun h ↦ h.2.not_ge hyt
        simp only [hnot, ↓reduceIte, zero_add]
        exact norm_sub_le_integral_of_Icc_left hc_left hd_left ha_left
          ⟨hx.1, hxy.trans hyt⟩ ⟨hy.1, hyt⟩ hxy
      · rcases le_or_gt x t₀ with hxt | htx
        · have hyes : x ≤ t₀ ∧ t₀ < y := ⟨hxt, hty⟩
          simp only [hyes]
          have h1 := norm_sub_le_integral_of_Icc_left hc_left hd_left ha_left
            ⟨hx.1, hxt⟩ ⟨ht_in.1, le_rfl⟩ hxt
          have h2 := norm_sub_le_integral_of_Icc_right hc_right hd_right ha_right
            ⟨le_rfl, ht_in.2⟩ ⟨hty.le, hy.2⟩ hty.le
          have hwy : w y = w_right y := by
            dsimp [w, w_right]
            rw [Function.update_of_ne hty.ne', Function.update_of_ne hty.ne']
          have hjump : ‖w_right t₀ - w t₀‖ = ‖velJump γ t₀‖ := by
            simp [w, w_right, velJump_def]
          have hint_adj :
              (∫ t in x..t₀, ‖deriv (deriv γ) t‖) + (∫ t in t₀..y, ‖deriv (deriv γ) t‖) =
                ∫ t in x..y, ‖deriv (deriv γ) t‖ :=
            intervalIntegral.integral_add_adjacent_intervals
              (ha_norm_int.mono_set
                (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hx)) ht_mem_uIcc))
              (ha_norm_int.mono_set
                (uIcc_subset_uIcc ht_mem_uIcc (mem_uIcc.mpr (Or.inl hy))))
          calc ‖w y - w x‖
            _ = ‖(w_right y - w_right t₀) + (w_right t₀ - w t₀) + (w t₀ - w x)‖ := by
                rw [hwy]; congr 1; abel
            _ ≤ ‖w_right y - w_right t₀‖ + ‖w_right t₀ - w t₀‖ + ‖w t₀ - w x‖ := by
                linarith [norm_add_le (w_right y - w_right t₀) (w_right t₀ - w t₀),
                  norm_add_le (w_right y - w_right t₀ + (w_right t₀ - w t₀)) (w t₀ - w x)]
            _ ≤ (∫ t in t₀..y, ‖deriv (deriv γ) t‖) + ‖velJump γ t₀‖ +
                  ∫ t in x..t₀, ‖deriv (deriv γ) t‖ := by
                gcongr
                rw [hjump]
            _ = ‖velJump γ t₀‖ + ∫ t in x..y, ‖deriv (deriv γ) t‖ := by linarith
        · have hnot : ¬ (x ≤ t₀ ∧ t₀ < y) := fun h ↦ htx.not_ge h.1
          simp only [hnot, ↓reduceIte, zero_add]
          have hwx : w x = w_right x := by
            dsimp [w, w_right]
            rw [Function.update_of_ne htx.ne', Function.update_of_ne htx.ne']
          have hwy : w y = w_right y := by
            dsimp [w, w_right]
            rw [Function.update_of_ne (htx.trans_le hxy).ne',
              Function.update_of_ne (htx.trans_le hxy).ne']
          rw [hwx, hwy]
          exact norm_sub_le_integral_of_Icc_right hc_right hd_right ha_right
            ⟨htx.le, hx.2⟩ ⟨(htx.trans_le hxy).le, hy.2⟩ hxy
    · have hnot : ¬ (x ≤ t₀ ∧ t₀ < y) := fun h ↦ ht_in ⟨hx.1.trans h.1, h.2.le.trans hy.2⟩
      simp only [hnot, ↓reduceIte, zero_add]
      have hcc_ne : ∀ t ∈ Icc c d, t ≠ t₀ := fun t ht hteq ↦ ht_in (hteq ▸ ht)
      have hc_cd : ContinuousOn w (Icc c d) := by
        refine (hc_v.mono fun t ht ↦ ⟨hIcc ht, hcc_ne t ht⟩).congr fun t ht ↦ ?_
        exact Function.update_of_ne (hcc_ne t ht) _ _
      have hd_cd : ∀ t ∈ Ioo c d, HasDerivAt w (deriv (deriv γ) t) t := fun t ht ↦ by
        have hne : t ≠ t₀ := hcc_ne t (Ioo_subset_Icc_self ht)
        have heq : w =ᶠ[𝓝 t] deriv γ := Filter.eventually_of_mem
          (isOpen_compl_singleton.mem_nhds hne) fun s hs ↦ Function.update_of_ne hs _ _
        exact (hd_v t ⟨hIcc (Ioo_subset_Icc_self ht), hne⟩).congr_of_eventuallyEq heq
      have hbound : ∀ᵐ t, t ∈ Ioo x y → ‖deriv w t‖ ≤ ‖deriv (deriv γ) t‖ :=
        Eventually.of_forall fun t ht ↦ by
          rw [(hd_cd t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩).deriv]
      have hint_xy : IntervalIntegrable (fun t ↦ ‖deriv (deriv γ) t‖) volume x y :=
        ha_norm_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hx))
          (mem_uIcc.mpr (Or.inl hy)))
      exact norm_sub_le_integral_of_norm_deriv_le_of_le hxy
        (hc_cd.mono (Icc_subset_Icc hx.1 hy.2))
        (fun t ht ↦ (hd_cd t ⟨hx.1.trans_lt ht.1,
          ht.2.trans_le hy.2⟩).differentiableAt.differentiableWithinAt)
        hbound hint_xy
  let M := ‖velJump γ t₀‖ + ∫ t in c..d, ‖deriv (deriv γ) t‖
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
  refine iSup_le fun ⟨n, ⟨u, hu, hu_mem⟩⟩ ↦ ?_
  have hterm : ∀ i ∈ Finset.range n,
      edist (w (u (i + 1))) (w (u i)) ≤
        ENNReal.ofReal ((if u i ≤ t₀ ∧ t₀ < u (i + 1) then ‖velJump γ t₀‖ else 0) +
          ∫ t in u i..u (i + 1), ‖deriv (deriv γ) t‖) := by
    intro i _
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal
      (hstep (u i) (u (i + 1)) (hu_mem i).2 (hu_mem (i + 1)).2 (hu i.le_succ))
  refine (Finset.sum_le_sum hterm).trans ?_
  have hnonneg : ∀ i, 0 ≤ (if u i ≤ t₀ ∧ t₀ < u (i + 1) then ‖velJump γ t₀‖ else 0) +
      ∫ t in u i..u (i + 1), ‖deriv (deriv γ) t‖ := fun i ↦ by
    have h1 : 0 ≤ (if u i ≤ t₀ ∧ t₀ < u (i + 1) then ‖velJump γ t₀‖ else 0) := by
      split_ifs <;> positivity
    have h2 : 0 ≤ ∫ t in u i..u (i + 1), ‖deriv (deriv γ) t‖ :=
      intervalIntegral.integral_nonneg (hu i.le_succ) fun _ _ ↦ norm_nonneg _
    exact add_nonneg h1 h2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnonneg i)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_add_distrib]
  have hjump_sum : ∑ i ∈ Finset.range n,
      (if u i ≤ t₀ ∧ t₀ < u (i + 1) then ‖velJump γ t₀‖ else 0) ≤ ‖velJump γ t₀‖ := by
    by_cases h_ex : ∃ i ∈ Finset.range n, u i ≤ t₀ ∧ t₀ < u (i + 1)
    · obtain ⟨k, hk, hk_cond⟩ := h_ex
      rw [Finset.sum_eq_single k]
      · simp [hk_cond]
      · intro i hi hne
        rw [Finset.mem_range] at hi hk
        have hnot : ¬ (u i ≤ t₀ ∧ t₀ < u (i + 1)) := by
          rintro ⟨hi1, hi2⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hi2.not_ge ((hu (by omega : i + 1 ≤ k)).trans hk_cond.1)
          · exact hk_cond.2.not_ge ((hu (by omega : k + 1 ≤ i)).trans hi1)
        simp [hnot]
      · intro hnk; exact absurd hk hnk
    · push Not at h_ex
      rw [Finset.sum_eq_zero]
      · positivity
      · intro i hi
        have hnot : ¬ (u i ≤ t₀ ∧ t₀ < u (i + 1)) := fun ⟨h1, h2⟩ ↦ h2.not_ge (h_ex i hi h1)
        simp [hnot]
  have hint_sum : ∑ i ∈ Finset.range n, ∫ t in u i..u (i + 1), ‖deriv (deriv γ) t‖ ≤
      ∫ t in c..d, ‖deriv (deriv γ) t‖ := by
    have hint_adj : ∀ k < n,
        IntervalIntegrable (fun t ↦ ‖deriv (deriv γ) t‖) volume (u k) (u (k + 1)) := by
      intro k _
      exact ha_norm_int.mono_set (uIcc_subset_uIcc
        (mem_uIcc.mpr (Or.inl (hu_mem k).2))
        (mem_uIcc.mpr (Or.inl (hu_mem (k + 1)).2)))
    rw [intervalIntegral.sum_integral_adjacent_intervals hint_adj]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [intervalIntegral.integral_same]
      exact intervalIntegral.integral_nonneg hcd_le fun _ _ ↦ norm_nonneg _
    · have hu0n : u 0 ≤ u n := hu (Nat.zero_le n)
      rw [intervalIntegral.integral_of_le hu0n, intervalIntegral.integral_of_le hcd_le]
      exact setIntegral_mono_set
        ha_norm_int.1
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Ioc_subset_Ioc (hu_mem 0).2.1 (hu_mem n).2.2).eventuallySubset
  exact add_le_add hjump_sum hint_sum

/-- Theorem 3.5 (`\label{thm:impulse}`, Stieltjes vector-measure form): the atom at `t₀` of the
distributional-derivative vector measure `F = D p` equals `p₊ - p₋ = m • Δv`, and for `m > 0`
it is nonzero if and only if `Δv ≠ 0`. -/
theorem vectorMeasure_clampedMomentum_singleton {I : Set ℝ} {t₀ a b m : ℝ} {γ : ℝ → ℝ³}
    (hγ : IsTeleportationTrajectory I t₀ γ) (hat : a < t₀) (htb : t₀ < b)
    (hbv : BoundedVariationOn (clampedMomentum m γ a b t₀) Set.univ) :
    hbv.vectorMeasure {t₀} = linearMomentum m (rightVelLim γ t₀) -
      linearMomentum m (leftVelLim γ t₀) ∧
      hbv.vectorMeasure {t₀} = m • velJump γ t₀ ∧
      (0 < m → (hbv.vectorMeasure {t₀} ≠ 0 ↔ velJump γ t₀ ≠ 0)) := by
  have h_left : Function.leftLim (clampedMomentum m γ a b t₀) t₀ =
      linearMomentum m (leftVelLim γ t₀) := by
    apply leftLim_eq_of_tendsto
    refine ((tendsto_leftVelLim hγ).const_smul m).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hat] with t ht
    have hφ : a ⊔ (b ⊓ t) = t := by
      rw [inf_of_le_right (ht.2.le.trans htb.le), sup_of_le_right ht.1.le]
    simp only [clampedMomentum, hφ, Function.update_of_ne ht.2.ne]
    rw [linearMomentum_def]
  have h_right : Function.rightLim (clampedMomentum m γ a b t₀) t₀ =
      linearMomentum m (rightVelLim γ t₀) := by
    apply rightLim_eq_of_tendsto
    refine ((tendsto_rightVelLim hγ).const_smul m).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT htb] with t ht
    have hφ : a ⊔ (b ⊓ t) = t := by
      rw [inf_of_le_right ht.2.le, sup_of_le_right (hat.le.trans ht.1.le)]
    simp only [clampedMomentum, hφ, Function.update_of_ne ht.1.ne']
    rw [linearMomentum_def]
  have hvm : hbv.vectorMeasure {t₀} =
      linearMomentum m (rightVelLim γ t₀) - linearMomentum m (leftVelLim γ t₀) := by
    rw [hbv.vectorMeasure_singleton, h_right, h_left]
  refine ⟨hvm, ?_, fun hm ↦ ?_⟩
  · rw [hvm, linearMomentum_sub, velJump_def, linearMomentum_def]
  · rw [hvm, linearMomentum_sub, velJump_def, linearMomentum_def, ne_eq, smul_eq_zero,
      not_or]
    exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hm.ne', hv⟩⟩

/-- Unconditional regularized impulse (`\label{thm:impulse}` proof):
`m v(t₀ + ε) - m v(t₀ - ε) → m Δv` as `ε → 0⁺`. -/
theorem tendsto_regularizedImpulse {I : Set ℝ} {t₀ m : ℝ} {γ : ℝ → ℝ³}
    (hγ : IsTeleportationTrajectory I t₀ γ) :
    Tendsto (fun ε ↦ linearMomentum m (deriv γ (t₀ + ε)) - linearMomentum m (deriv γ (t₀ - ε)))
      (𝓝[>] 0) (𝓝 (m • velJump γ t₀)) := by
  have h1 : Tendsto (fun ε : ℝ ↦ t₀ + ε) (𝓝[>] 0) (𝓝[>] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto (fun _ : ℝ ↦ t₀) (𝓝[>] 0) (𝓝 t₀) := tendsto_const_nhds
      have hadd := hc.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      rwa [add_zero] at hadd
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact lt_add_of_pos_right t₀ hε
  have h2 : Tendsto (fun ε : ℝ ↦ t₀ - ε) (𝓝[>] 0) (𝓝[<] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto (fun _ : ℝ ↦ t₀) (𝓝[>] 0) (𝓝 t₀) := tendsto_const_nhds
      have hsub := hc.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      rwa [sub_zero] at hsub
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact sub_lt_self t₀ hε
  have hp := ((tendsto_rightVelLim hγ).comp h1).const_smul m
  have hm := ((tendsto_leftVelLim hγ).comp h2).const_smul m
  rw [velJump_def, smul_sub]
  simp_rw [linearMomentum_def]
  exact hp.sub hm

/-! ### Erratum Counterexample and Non-Vacuity Witness -/

/-- Erratum counterexample trajectory for Theorem `\label{thm:impulse}` (`Teleportation_RBEF.tex`
lines 392–415): `γ(t) = e₀` for `t < 0` and `γ(t) = (t⁵ cos(t⁻²)) e₀` for `t ≥ 0`. -/
def errataTraj (t : ℝ) : ℝ³ :=
  (if t < 0 then (1 : ℝ) else t ^ 5 * Real.cos (t⁻¹ ^ 2)) • EuclideanSpace.single 0 (1 : ℝ)

private lemma hasDerivAt_errataScalar {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ 5 * Real.cos (s⁻¹ ^ 2))
      (5 * t ^ 4 * Real.cos (t⁻¹ ^ 2) + 2 * t ^ 2 * Real.sin (t⁻¹ ^ 2)) t := by
  have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
  have hsq : HasDerivAt (fun s : ℝ ↦ s⁻¹ ^ 2) ((2 * t⁻¹) * -(t ^ 2)⁻¹) t :=
    ((hasDerivAt_pow 2 t⁻¹).comp t hinv).congr_deriv (by norm_num)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s⁻¹ ^ 2))
      (-Real.sin (t⁻¹ ^ 2) * ((2 * t⁻¹) * -(t ^ 2)⁻¹)) t := hsq.cos
  have hmul := (hasDerivAt_pow 5 t).mul hcos
  convert hmul using 1
  field_simp
  ring

/-- `errataTraj` satisfies all hypotheses of Definition 3.1 (`IsTeleportationTrajectory`) and
teleports at `t₀ = 0` (`P₋ = e₀`, `P₊ = 0`, `v₋ = v₊ = 0`). -/
theorem teleportsAt_errataTraj : TeleportsAt Set.univ 0 errataTraj := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 (1 : ℝ)
  have h_cd : ContDiffOn ℝ 2 errataTraj (Set.univ \ {0}) := by
    intro t ht
    have hne : t ≠ 0 := ht.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : errataTraj =ᶠ[𝓝 t] fun _ ↦ e₀ := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s (hs : s < 0)
        rw [errataTraj, ite_eq_left hs, one_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
    · have heq : errataTraj =ᶠ[𝓝 t] fun s ↦ (s ^ 5 * Real.cos (s⁻¹ ^ 2)) • e₀ := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s (hs : 0 < s)
        rw [errataTraj, ite_eq_right (not_lt.mpr hs.le)]
      have hc : ContDiffAt ℝ 2 (fun s : ℝ ↦ (s ^ 5 * Real.cos (s⁻¹ ^ 2)) • e₀) t :=
        ((contDiffAt_id.pow 5).mul ((contDiffAt_inv ℝ hne).pow 2).cos).smul contDiffAt_const
      exact (hc.congr_of_eventuallyEq heq).contDiffWithinAt
  have hP_left : Tendsto errataTraj (𝓝[<] 0) (𝓝 e₀) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [errataTraj, ite_eq_left ht, one_smul]
  have hP_right : Tendsto errataTraj (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖errataTraj t‖ ≤ |t| ^ 5 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hne : ¬ t < 0 := not_lt.mpr ht.le
      rw [errataTraj, ite_eq_right hne, norm_smul, Real.norm_eq_abs,
        show ‖e₀‖ = 1 by simp [e₀], mul_one, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ 5) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun t : ℝ ↦ |t| ^ 5) 0 := by fun_prop
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hlim
  have hv_left : Tendsto (deriv errataTraj) (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    have heq : errataTraj =ᶠ[𝓝 t] fun _ ↦ e₀ := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < 0)
      rw [errataTraj, ite_eq_left hs, one_smul]
    rw [heq.deriv_eq]; simp
  have hv_right : Tendsto (deriv errataTraj) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖deriv errataTraj t‖ ≤ 5 * |t| ^ 4 + 2 * |t| ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have heq : errataTraj =ᶠ[𝓝 t] fun s ↦ (s ^ 5 * Real.cos (s⁻¹ ^ 2)) • e₀ := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
        rw [errataTraj, ite_eq_right (not_lt.mpr hs.le)]
      rw [heq.deriv_eq, ((hasDerivAt_errataScalar ht.ne').smul_const e₀).deriv,
        norm_smul, Real.norm_eq_abs, show ‖e₀‖ = 1 by simp [e₀], mul_one]
      calc |5 * t ^ 4 * Real.cos (t⁻¹ ^ 2) + 2 * t ^ 2 * Real.sin (t⁻¹ ^ 2)|
        _ ≤ |5 * t ^ 4 * Real.cos (t⁻¹ ^ 2)| + |2 * t ^ 2 * Real.sin (t⁻¹ ^ 2)| := abs_add_le _ _
        _ ≤ 5 * |t| ^ 4 * 1 + 2 * |t| ^ 2 * 1 := by
            gcongr
            · rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow]
              exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            · rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow]
              exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = 5 * |t| ^ 4 + 2 * |t| ^ 2 := by ring
    have hlim : Tendsto (fun t : ℝ ↦ 5 * |t| ^ 4 + 2 * |t| ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun t : ℝ ↦ 5 * |t| ^ 4 + 2 * |t| ^ 2) 0 := by fun_prop
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hlim
  have hT : IsTeleportationTrajectory Set.univ 0 errataTraj :=
    ⟨isOpen_univ, ordConnected_univ, mem_univ 0, h_cd,
      ⟨e₀, hP_left⟩, ⟨0, hP_right⟩, ⟨0, hv_left⟩, ⟨0, hv_right⟩⟩
  refine ⟨hT, ?_⟩
  rw [rightPosLim_eq_of_tendsto hP_right, leftPosLim_eq_of_tendsto hP_left]
  intro h0
  have := congr_arg (fun v : ℝ³ ↦ v 0) h0
  simp [e₀] at this

/-- For any value `c` assigned at `t = 0`, the velocity `deriv errataTraj` fails to have
bounded variation on `[0, 1]`, refuting the unrestricted BV claim in Theorem
`\label{thm:impulse}`. -/
theorem not_boundedVariationOn_errataTraj (c : ℝ³) :
    ¬ BoundedVariationOn (Function.update (deriv errataTraj) 0 c) (Set.Icc 0 1) := by
  intro hbv
  let g := Function.update (deriv errataTraj) 0 c
  let e₀ : ℝ³ := EuclideanSpace.single 0 (1 : ℝ)
  let α : ℕ → ℝ := fun k ↦ Real.pi * (k : ℝ) + Real.pi / 2
  let t : ℕ → ℝ := fun k ↦ Real.sqrt (α k)⁻¹
  have hα_gt : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) < α k := fun k hk ↦ by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp [α]; nlinarith
  have ht_pos : ∀ k : ℕ, 1 ≤ k → 0 < t k := fun k hk ↦
    Real.sqrt_pos.mpr (inv_pos.mpr (by linarith [hα_gt k hk]))
  have ht_le_one : ∀ k : ℕ, 1 ≤ k → t k ≤ 1 := fun k hk ↦ by
    have hinv : (α k)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith [hα_gt k hk])).mpr (hα_gt k hk).le
    simpa [t] using Real.sqrt_le_one.mpr hinv
  have ht_anti : ∀ k : ℕ, 1 ≤ k → t (k + 1) ≤ t k := fun k hk ↦ by
    apply Real.sqrt_le_sqrt
    apply inv_anti₀ (by linarith [hα_gt k hk])
    dsimp [α]; push_cast; linarith [Real.pi_pos]
  have ht_sq_inv : ∀ k : ℕ, 1 ≤ k → (t k)⁻¹ ^ 2 = α k := fun k hk ↦ by
    have hpos : 0 < (α k)⁻¹ := inv_pos.mpr (by linarith [hα_gt k hk])
    dsimp [t]
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_inv]
  have ht_sq : ∀ k : ℕ, 1 ≤ k → (t k) ^ 2 = (α k)⁻¹ := fun k hk ↦
    Real.sq_sqrt (inv_pos.mpr (by linarith [hα_gt k hk])).le
  have hderiv_at : ∀ s : ℝ, 0 < s →
      g s = (5 * s ^ 4 * Real.cos (s⁻¹ ^ 2) + 2 * s ^ 2 * Real.sin (s⁻¹ ^ 2)) • e₀ := by
    intro s hs
    have heq : errataTraj =ᶠ[𝓝 s] fun u ↦ (u ^ 5 * Real.cos (u⁻¹ ^ 2)) • e₀ := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with u (hu : 0 < u)
      rw [errataTraj, ite_eq_right (not_lt.mpr hu.le)]
    rw [show g s = deriv errataTraj s from Function.update_of_ne hs.ne' c (deriv errataTraj),
      heq.deriv_eq, ((hasDerivAt_errataScalar hs.ne').smul_const e₀).deriv]
  have hcos_α : ∀ k : ℕ, Real.cos (α k) = 0 := fun k ↦ by
    dsimp [α]
    rw [Real.cos_add_pi_div_two, mul_comm Real.pi (k : ℝ), Real.sin_nat_mul_pi, neg_zero]
  have hsin_α_succ : ∀ k : ℕ, Real.sin (α (k + 1)) = -Real.sin (α k) := fun k ↦ by
    have heq : α (k + 1) = α k + Real.pi := by dsimp [α]; push_cast; ring
    rw [heq, Real.sin_add_pi]
  have hsin_α_abs : ∀ k : ℕ, |Real.sin (α k)| = 1 := fun k ↦ by
    have hsq : Real.sin (α k) ^ 2 = 1 := by simpa [hcos_α k] using Real.sin_sq_add_cos_sq (α k)
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  have hed_step : ∀ k : ℕ, 1 ≤ k →
      ENNReal.ofReal (2 / α (k + 1)) ≤ edist (g (t k)) (g (t (k + 1))) := by
    intro k hk
    have hk1 : 1 ≤ k + 1 := by omega
    rw [hderiv_at (t k) (ht_pos k hk), hderiv_at (t (k + 1)) (ht_pos (k + 1) hk1),
      ht_sq_inv k hk, ht_sq_inv (k + 1) hk1, hcos_α k, hcos_α (k + 1), hsin_α_succ k]
    simp only [mul_zero, zero_add, mul_neg, edist_dist, dist_eq_norm]
    have hsub : (2 * t k ^ 2 * Real.sin (α k)) • e₀ -
        (-(2 * t (k + 1) ^ 2 * Real.sin (α k))) • e₀ =
        (2 * (t k ^ 2 + t (k + 1) ^ 2) * Real.sin (α k)) • e₀ := by
      rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, show ‖e₀‖ = 1 by simp [e₀], mul_one,
      abs_mul, hsin_α_abs k, mul_one, ht_sq k hk, ht_sq (k + 1) hk1,
      abs_of_pos (by have := ht_pos k hk; have := ht_pos (k + 1) hk1; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hp1 : 0 < (α k)⁻¹ := inv_pos.mpr (by linarith [hα_gt k hk])
    linarith [show 2 / α (k + 1) = 2 * (α (k + 1))⁻¹ by rw [div_eq_mul_inv]]
  have hsum_bd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (2 / α (k + 2)) ≤ (eVariationOn g (Set.Icc 0 1)).toReal := by
    intro N
    let u : ℕ → ℝ := fun i ↦ if i ≤ N then t (N + 1 - i) else t 1
    have hu_mono : Monotone u := by
      refine monotone_nat_of_le_succ fun i ↦ ?_
      by_cases hi : i + 1 ≤ N
      · have hi0 : i ≤ N := by omega
        simp only [u, hi0, hi, ↓reduceIte]
        have h_eq : N + 1 - i = (N + 1 - (i + 1)) + 1 := by omega
        rw [h_eq]
        exact ht_anti _ (by omega)
      · by_cases hi0 : i ≤ N
        · have heq : i = N := by omega
          subst heq
          simp [u]
        · simp [u, hi0, hi]
    have hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      by_cases hi : i ≤ N
      · simp only [u, hi, ↓reduceIte]
        exact ⟨(ht_pos _ (by omega)).le, ht_le_one _ (by omega)⟩
      · simp only [u, hi, ↓reduceIte]
        exact ⟨(ht_pos 1 le_rfl).le, ht_le_one 1 le_rfl⟩
    have h_esum : (∑ k ∈ Finset.range N, ENNReal.ofReal (2 / α (k + 2))) ≤
        eVariationOn g (Set.Icc 0 1) := by
      calc ∑ k ∈ Finset.range N, ENNReal.ofReal (2 / α (k + 2))
        _ = ∑ i ∈ Finset.range N, ENNReal.ofReal (2 / α (N - i + 1)) := by
            rw [← Finset.sum_range_reflect (fun k ↦ ENNReal.ofReal (2 / α (k + 2))) N]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' : i < N := Finset.mem_range.mp hi
            rw [show N - 1 - i + 2 = N - i + 1 by omega]
        _ ≤ ∑ i ∈ Finset.range N, edist (g (u (i + 1))) (g (u i)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            have hi0 : i ≤ N := hi.le
            have hi1 : i + 1 ≤ N := hi
            simp only [u, hi0, hi1, ↓reduceIte]
            rw [show N + 1 - i = (N - i) + 1 by omega, show N + 1 - (i + 1) = N - i by omega]
            exact hed_step (N - i) (by omega)
        _ ≤ eVariationOn g (Set.Icc 0 1) := eVariationOn.sum_le hu_mono hu_mem
    have h_toReal := ENNReal.toReal_mono hbv h_esum
    rwa [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
      Finset.sum_congr rfl (fun k _ ↦ ENNReal.toReal_ofReal (by
        have := hα_gt (k + 2) (by omega); positivity))] at h_toReal
  have h_summ : Summable (fun k : ℕ ↦ 2 / α (k + 2)) :=
    summable_of_sum_range_le (fun k ↦ by have := hα_gt (k + 2) (by omega); positivity) hsum_bd
  have h_harm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (h_summ.mul_left Real.pi)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hα_le : α (k + 2) ≤ 2 * Real.pi * ((k : ℝ) + 2) := by
      dsimp [α]; push_cast; nlinarith [Real.pi_pos]
    rw [mul_div_assoc', div_le_div_iff₀ hk_pos (by positivity)]
    nlinarith
  have h_harm0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    rw [← summable_nat_add_iff 2]
    simpa [Nat.cast_add, Nat.cast_ofNat] using h_harm
  exact Real.not_summable_one_div_natCast h_harm0

/-- Joint intended-domain non-vacuity witness: a mass `m = 2` trajectory on `ℝ` jumping at
`t₀ = 0` from `(0, 0, 0)` with velocity `(1, 0, 0)` to `(1, 0, 0)` with velocity `(0, 1, 0)`,
having finite bounded variation momentum and nonzero Stieltjes vector-measure atom `m Δv`. -/
theorem nontrivialTeleportationWitness :
    ∃ (γ : ℝ → ℝ³) (m : ℝ), 0 < m ∧ TeleportsAt Set.univ 0 γ ∧
      ¬ IsMomentumCompatible γ 0 ∧
      LocallyBoundedVariationOn (Function.update (deriv γ) 0 (leftVelLim γ 0)) Set.univ ∧
      posJump γ 0 = EuclideanSpace.single 0 1 ∧
      velJump γ 0 = EuclideanSpace.single 1 1 - EuclideanSpace.single 0 1 := by
  let e₀ : ℝ³ := EuclideanSpace.single 0 1
  let e₁ : ℝ³ := EuclideanSpace.single 1 1
  let γ_left : ℝ → ℝ³ := fun t ↦ t • e₀
  let γ_right : ℝ → ℝ³ := fun t ↦ e₀ + t • e₁
  let γ : ℝ → ℝ³ := fun t ↦ if t < 0 then γ_left t else γ_right t
  have h1 : ContDiffOn ℝ 2 γ_left Set.univ := (contDiff_id.smul contDiff_const).contDiffOn
  have h2 : ContDiffOn ℝ 2 γ_right Set.univ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  obtain ⟨hT, hP_left, hP_right, hv_left, hv_right⟩ :=
    isTeleportationTrajectory_of_branches isOpen_univ ordConnected_univ (mem_univ 0) h1 h2
  have hd_left : ∀ t : ℝ, deriv γ_left t = e₀ := fun t ↦
    (by simpa using (hasDerivAt_id t).smul_const e₀ : HasDerivAt γ_left e₀ t).deriv
  have hd_right : ∀ t : ℝ, deriv γ_right t = e₁ := fun t ↦ by
    have h := ((hasDerivAt_id t).smul_const e₁).const_add e₀
    rw [one_smul] at h
    exact h.deriv
  have hpos : posJump γ 0 = e₀ := by
    rw [posJump_def, hP_left, hP_right]; simp [γ_left, γ_right]
  have hvel : velJump γ 0 = e₁ - e₀ := by
    rw [velJump_def, hv_left, hv_right, hd_left 0, hd_right 0]
  have htele : TeleportsAt Set.univ 0 γ := by
    rw [teleportsAt_iff_posJump_ne_zero]
    refine ⟨hT, ?_⟩
    rw [hpos]
    intro h0
    have := congr_arg (fun v : ℝ³ ↦ v 0) h0
    simp [e₀] at this
  have hcompat : ¬ IsMomentumCompatible γ 0 := by
    rw [isMomentumCompatible_def, hvel]
    intro h0
    have := congr_arg (fun v : ℝ³ ↦ v 1) h0
    simp [e₀, e₁] at this
  have hbv : LocallyBoundedVariationOn (Function.update (deriv γ) 0 (leftVelLim γ 0)) Set.univ := by
    intro a b _ _
    let v := Function.update (deriv γ) 0 (leftVelLim γ 0)
    have hv_eq : ∀ t, v t = if t ≤ 0 then e₀ else e₁ := by
      intro t
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have heq : γ =ᶠ[𝓝 t] γ_left :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs ↦ ite_eq_left hs
        have hd : deriv γ t = e₀ := by rw [heq.deriv_eq, hd_left t]
        simp [v, Function.update_of_ne hlt.ne, hd, hlt.le]
      · have h0 : leftVelLim γ 0 = e₀ := by rw [hv_left, hd_left 0]
        simp [v, h0]
      · have heq : γ =ᶠ[𝓝 t] γ_right :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s (hs : 0 < s) ↦
            ite_eq_right (not_lt.mpr hs.le)
        have hd : deriv γ t = e₁ := by rw [heq.deriv_eq, hd_right t]
        simp [v, Function.update_of_ne hgt.ne', hd, not_le.mpr hgt]
    refine ne_top_of_le_ne_top (b := edist e₀ e₁) (edist_ne_top _ _) ?_
    refine iSup_le fun ⟨n, ⟨u, hu, _⟩⟩ ↦ ?_
    by_cases h_cross : ∃ i < n, u i ≤ 0 ∧ 0 < u (i + 1)
    · obtain ⟨k, hk_lt, hk_le, hk_gt⟩ := h_cross
      have hother : ∀ i ∈ Finset.range n, i ≠ k → edist (v (u (i + 1))) (v (u i)) = 0 := by
        intro i _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hi1 : u (i + 1) ≤ 0 := (hu (by omega : i + 1 ≤ k)).trans hk_le
          have hi0 : u i ≤ 0 := (hu (by omega : i ≤ i + 1)).trans hi1
          simp [hv_eq, hi0, hi1]
        · have hi0 : 0 < u i := hk_gt.trans_le (hu (by omega : k + 1 ≤ i))
          have hi1 : 0 < u (i + 1) := hi0.trans_le (hu (by omega : i ≤ i + 1))
          simp [hv_eq, not_le.mpr hi0, not_le.mpr hi1]
      rw [Finset.sum_eq_single k hother (fun hk_n ↦ absurd (Finset.mem_range.mpr hk_lt) hk_n)]
      simp [hv_eq, hk_le, not_le.mpr hk_gt, edist_comm]
    · push Not at h_cross
      have hzero : ∀ i ∈ Finset.range n, edist (v (u (i + 1))) (v (u i)) = 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hi0 : u i ≤ 0
        · have hi1 : u (i + 1) ≤ 0 := h_cross i hi hi0
          simp [hv_eq, hi0, hi1]
        · have hi1 : ¬ u (i + 1) ≤ 0 := fun hle ↦ hi0 ((hu i.le_succ).trans hle)
          simp [hv_eq, hi0, hi1]
      rw [Finset.sum_eq_zero hzero]
      simp
  exact ⟨γ, 2, by norm_num, htele, hcompat, hbv, hpos, hvel⟩

end

end Papers.arxiv_2608_03827

