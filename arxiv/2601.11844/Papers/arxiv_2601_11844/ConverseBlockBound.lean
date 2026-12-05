module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11844.ConverseSliceSetup

import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Section V Single-Block Subsystem Fano & Noise-Alignment Converse

Completes the finite-blocklength subsystem converse for Section V of Bi and Wigger
(`arXiv:2601.11844v1`):

1. **Transmitter-side Fano + noise-alignment shear bound (`subsys_P2_fano_shear_bound`,
   `subsys_P2_avg_bound`)**: bounds the entropy sum on $\mathcal{V}^{\mathrm{Tx}}(\sigma)$ given
   $\mathcal{V}^{\mathrm{Rx}}(\sigma(1))$ via sequential Fano decoding across steps $m \ge 2$ and
   noisy-shear comparison (`channelMutualInfo_prod_noise_shear_le`).
2. **Almost-sure slice bound & mutual-information power bound (`subsys_slice_bound_ae`,
   `subsys_I_full_int_le`)**: combines the receiver-side and transmitter-side bounds via the
   mutual-information chain rule (`mutualInfoRV_prod_chain_rule`) and Gaussian KL channel
   capacity (`mutualInfoRV_awgn_kl_bound`).
3. **Single-block subsystem bound (`sum_subsysSubIvaSet_log_le`)**: integrates over fading and
   non-subsystem messages to establish the finite-blocklength Lemma 2 inequality.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section V, Lemma 2 `\label{lma:upper_bound_lemma}`, `\eqref{eq:p1_new_full}`–line 947:
  `sum_subsysSubIvaSet_log_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix ComplexOrder

private lemma measurable_subsysRxJ0_slice {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (a1 : SubsysA1 K r hK L σ) (a2 : SubsysA2 K r L σ) :
    Measurable (fun z : SubsysZTuple K n hK σ ↦ subsysRxJ0 hK code σ a3H (a1, a2) z) := by
  refine Measurable.of_eval fun s ↦ ?_
  change Measurable (fun z : SubsysZTuple K n hK σ ↦
    subsysSigJ0 hK code σ a3H (a1, a2) s + z.1.1 s)
  exact measurable_const.add ((measurable_pi_apply s).comp (measurable_fst.comp measurable_fst))

private lemma measurable_subsysRxF_slice {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (a1 : SubsysA1 K r hK L σ) (a2 : SubsysA2 K r L σ) :
    Measurable (fun z : SubsysZTuple K n hK σ ↦ subsysRxF hK code σ a3H (a1, a2) z) := by
  refine Measurable.of_eval fun s ↦ Measurable.of_eval fun p ↦ ?_
  have hch : ∀ z : SubsysZTuple K n hK σ, subsysRxF hK code σ a3H (a1, a2) z s p =
      (∑ k' : {k' : Fin K // k' ≠ p.1.1},
        a3H.2 s ⟨(p.1.1, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H (a1, a2) k'.1 s) +
        ((subsysNoiseEquiv hK σ).symm z) s p.1.1 := fun z ↦ by
    rw [subsysRxF_apply, channelOutput_apply]
  simp_rw [hch]
  exact measurable_const.add
    ((measurable_pi_apply p.1.1).comp
      ((measurable_pi_apply s).comp (subsysNoiseEquiv hK σ).symm.measurable))

private lemma subsys_P2_shear_bound {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (hL : ∀ a, 1 ≤ L a) (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (hHne : ∀ (s : Fin n) (p : OffDiagPair K), a3H.2 s p ≠ 0)
    (a1 : SubsysA1 K r hK L σ) :
    (mutualInfoRV Prod.fst
        (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
          (subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2, subsysRxF hK code σ a3H (a1, ω.1) ω.2))
        ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).toReal ≤
      (mutualInfoRV Prod.fst
        (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
          subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
        ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).toReal + subsysNoiseTerm hK L σ a3H := by
  let _ : IsProbabilityMeasure (subsysMu2 L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZ1 n) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZ2 n hK σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZ3 n hK σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZtot n hK σ) := inferInstance
  let t0 : Fin K := σ ⟨0, by omega⟩
  let j0 : Fin K := σ ⟨1, by omega⟩
  have hjt : j0 ≠ t0 := fun h ↦ by
    have hv := congrArg Fin.val (σ.injective h); dsimp only at hv; omega
  let trans2 : ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) ≃ᵐ
      ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) :=
    { toFun := fun y ↦ (fun s ↦ y.1 s - subsysKnownJ0 hK hL code σ a3H a1 s,
        fun s p ↦ y.2 s p - subsysKnownF hK hL code σ a3H a1 s p)
      invFun := fun y ↦ (fun s ↦ y.1 s + subsysKnownJ0 hK hL code σ a3H a1 s,
        fun s p ↦ y.2 s p + subsysKnownF hK hL code σ a3H a1 s p)
      left_inv := fun y ↦ Prod.ext (funext fun s ↦ by ring)
        (funext fun s ↦ funext fun p ↦ by ring)
      right_inv := fun y ↦ Prod.ext (funext fun s ↦ by ring)
        (funext fun s ↦ funext fun p ↦ by ring)
      measurable_toFun :=
        (Measurable.of_eval fun s ↦ ((measurable_pi_apply s).comp measurable_fst).sub
          measurable_const).prodMk
          (Measurable.of_eval fun s ↦ Measurable.of_eval fun p ↦ by
            have hm : Measurable (fun y : (Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ) ↦
                y.2 s p) :=
              (measurable_pi_apply p).comp ((measurable_pi_apply s).comp measurable_snd)
            exact hm.sub measurable_const)
      measurable_invFun :=
        (Measurable.of_eval fun s ↦ ((measurable_pi_apply s).comp measurable_fst).add
          measurable_const).prodMk
          (Measurable.of_eval fun s ↦ Measurable.of_eval fun p ↦ by
            have hm : Measurable (fun y : (Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ) ↦
                y.2 s p) :=
              (measurable_pi_apply p).comp ((measurable_pi_apply s).comp measurable_snd)
            exact hm.add measurable_const) }
  let transJ0 : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
    { toFun := fun u s ↦ u s - subsysKnownJ0 hK hL code σ a3H a1 s
      invFun := fun u s ↦ u s + subsysKnownJ0 hK hL code σ a3H a1 s
      left_inv := fun u ↦ funext fun s ↦ by ring
      right_inv := fun u ↦ funext fun s ↦ by ring
      measurable_toFun :=
        Measurable.of_eval fun s ↦ (measurable_pi_apply s).sub measurable_const
      measurable_invFun :=
        Measurable.of_eval fun s ↦ (measurable_pi_apply s).add measurable_const }
  let f2 : SubsysA2 K r L σ → Fin n → ℂ := fun a2 s ↦ subsysTxSig hK code σ a3H (a1, a2) t0 s
  let h2 : Fin n → ℂ := fun s ↦ a3H.2 s ⟨(j0, t0), hjt⟩
  have hh2 : ∀ s, h2 s ≠ 0 := fun s ↦ hHne s ⟨(j0, t0), hjt⟩
  let g2 : Fin n → ↥(SubsysFSet hK σ) → ℂ := fun s p ↦ a3H.2 s ⟨(p.1.1, t0), p.1.2⟩
  let Y1_s : SubsysA2 K r L σ → ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) →
      Fin n → ℂ :=
    fun a2 z s ↦ h2 s * f2 a2 s + z.1 s
  let Y2_s : SubsysA2 K r L σ → ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) →
      Fin n → ↥(SubsysFSet hK σ) → ℂ :=
    fun a2 z s p ↦ g2 s p * f2 a2 s + z.2 s p
  have hY1_s_meas : Measurable (Function.uncurry Y1_s) :=
    measurable_from_prod_countable_right fun a2 ↦ Measurable.of_eval fun s ↦ by
      change Measurable fun z : (Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ) ↦
        h2 s * f2 a2 s + z.1 s
      exact measurable_const.add ((measurable_pi_apply s).comp measurable_fst)
  have hY2_s_meas : Measurable (Function.uncurry Y2_s) :=
    measurable_from_prod_countable_right fun a2 ↦ Measurable.of_eval fun s ↦
      Measurable.of_eval fun p ↦ by
        change Measurable fun z : (Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ) ↦
          g2 s p * f2 a2 s + z.2 s p
        exact measurable_const.add
          ((measurable_pi_apply p).comp ((measurable_pi_apply s).comp measurable_snd))
  have hcomp_eq :
      (trans2 ∘ fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
          (subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2, subsysRxF hK code σ a3H (a1, ω.1) ω.2)) =
        fun ω ↦ (Y1_s ω.1 ω.2.1, Y2_s ω.1 ω.2.1) := by
    ext ω
    · rename_i s
      simp only [Function.comp_apply, trans2, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        subsysRxJ0_split hK hL code σ a3H a1 ω.1 ω.2 s, Y1_s, h2, f2]
      ring
    · rename_i s p
      simp only [Function.comp_apply, trans2, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        subsysRxF_split hK hL code σ a3H a1 ω.1 ω.2 s p, Y2_s, g2, f2]
      ring
  have hcomp_j0 :
      (transJ0 ∘ fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
          subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2) =
        fun ω ↦ Y1_s ω.1 ω.2.1 := by
    ext ω s
    simp only [Function.comp_apply, transJ0, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      subsysRxJ0_split hK hL code σ a3H a1 ω.1 ω.2 s, Y1_s, h2, f2]
    ring
  have hmi_lhs :
      mutualInfoRV Prod.fst
          (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
            (subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2, subsysRxF hK code σ a3H (a1, ω.1) ω.2))
          ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) =
        mutualInfoRV Prod.fst
          (fun ω : SubsysA2 K r L σ × ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) ↦
            (Y1_s ω.1 ω.2, Y2_s ω.1 ω.2))
          ((subsysMu2 L hL σ).prod ((subsysPZ1 n).prod (subsysPZ2 n hK σ))) := by
    rw [← mutualInfoRV_comp_equiv_right measurable_fst.aemeasurable
      ((measurable_subsysRxJ0_a1 hK code σ a3H a1).prodMk
        (measurable_subsysRxF_a1 hK code σ a3H a1)).aemeasurable trans2,
      hcomp_eq]
    have hY12_meas : Measurable (Function.uncurry fun a2 z ↦ (Y1_s a2 z, Y2_s a2 z)) :=
      hY1_s_meas.prodMk hY2_s_meas
    exact mutualInfoRV_drop_snd_noise (subsysMu2 L hL σ)
      ((subsysPZ1 n).prod (subsysPZ2 n hK σ)) (subsysPZ3 n hK σ) hY12_meas
  have hmi_rhs :
      mutualInfoRV Prod.fst
          (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
            subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
          ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) =
        mutualInfoRV Prod.fst
          (fun ω : SubsysA2 K r L σ × ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) ↦
            Y1_s ω.1 ω.2)
          ((subsysMu2 L hL σ).prod ((subsysPZ1 n).prod (subsysPZ2 n hK σ))) := by
    rw [← mutualInfoRV_comp_equiv_right measurable_fst.aemeasurable
      (measurable_subsysRxJ0_a1 hK code σ a3H a1).aemeasurable transJ0, hcomp_j0]
    exact mutualInfoRV_drop_snd_noise (subsysMu2 L hL σ)
      ((subsysPZ1 n).prod (subsysPZ2 n hK σ)) (subsysPZ3 n hK σ) hY1_s_meas
  have hshear_enn := channelMutualInfo_prod_noise_shear_le (subsysMu2 L hL σ) f2
    (measurable_of_finite f2) h2 hh2 g2
  change mutualInfoRV Prod.fst
      (fun ω : SubsysA2 K r L σ × ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) ↦
        (Y1_s ω.1 ω.2, Y2_s ω.1 ω.2))
      ((subsysMu2 L hL σ).prod ((subsysPZ1 n).prod (subsysPZ2 n hK σ))) ≤
    mutualInfoRV Prod.fst
      (fun ω : SubsysA2 K r L σ × ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) ↦
        Y1_s ω.1 ω.2)
      ((subsysMu2 L hL σ).prod ((subsysPZ1 n).prod (subsysPZ2 n hK σ))) +
    ENNReal.ofReal
      (∑ s : Fin n, Real.log (1 + ∑ p : ↥(SubsysFSet hK σ), ‖g2 s p / h2 s‖ ^ 2))
    at hshear_enn
  have hnoise_eq : (∑ s : Fin n, Real.log (1 + ∑ p : ↥(SubsysFSet hK σ), ‖g2 s p / h2 s‖ ^ 2)) =
      subsysNoiseTerm hK L σ a3H := by
    refine Finset.sum_congr rfl fun s _ ↦ congrArg Real.log (congrArg (1 + ·) ?_)
    rw [← Finset.sum_coe_sort (SubsysFSet hK σ)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [norm_div, div_pow]
  rw [hnoise_eq, ← hmi_lhs, ← hmi_rhs] at hshear_enn
  have hfin_rhs :
      mutualInfoRV Prod.fst
        (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
          subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
        ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) ≠ ∞ := by
    let g0 : SubsysA2 K r L σ → SubsysZTuple K n hK σ → Fin n → ℂ :=
      fun a2 z ↦ subsysRxJ0 hK code σ a3H (a1, a2) z
    have hg0 : Measurable (Function.uncurry g0) := measurable_subsysRxJ0_a1 hK code σ a3H a1
    have hle := mutualInfoRV_prod_fst_le_ofReal_shannonEntropyReal (g := g0)
      (subsysMu2 L hL σ) (subsysPZtot n hK σ) hg0
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum_ne :
      mutualInfoRV Prod.fst
          (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
            subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
          ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) +
        ENNReal.ofReal (subsysNoiseTerm hK L σ a3H) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hfin_rhs, ENNReal.ofReal_ne_top⟩
  have htoReal := ENNReal.toReal_mono hsum_ne hshear_enn
  rw [ENNReal.toReal_add hfin_rhs ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by
    refine Finset.sum_nonneg fun s _ ↦ Real.log_nonneg (le_add_of_nonneg_right ?_)
    exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))] at htoReal
  exact htoReal

private lemma subsys_P2_fano_shear_bound {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (hL : ∀ a, 1 ≤ L a) (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (hHne : ∀ (s : Fin n) (p : OffDiagPair K), a3H.2 s p ≠ 0)
    (a1 : SubsysA1 K r hK L σ) :
    ∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ) ≤
      (mutualInfoRV Prod.fst
        (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
          subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
        ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).toReal +
        subsysNoiseTerm hK L σ a3H + ((SubsysP2 r σ).card : ℝ) * Real.log 2 +
        (∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ)) *
          ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
            {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ} := by
  classical
  let _ : IsProbabilityMeasure (subsysMu2 L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZtot n hK σ) := inferInstance
  let t0 : Fin K := σ ⟨0, by omega⟩
  let j0 : Fin K := σ ⟨1, by omega⟩
  let P1 := SubsysP1 r hK σ
  let P2 := SubsysP2 r σ
  have hdisj : Disjoint P1 P2 := disjoint_rxSubIvaSet_txSubIvaSet hK σ
  have hsum_P2 : ∑ a ∈ P2, Real.log (L a : ℝ) = ∑ a : ↥P2, Real.log (L a.1 : ℝ) :=
    (Finset.sum_coe_sort P2 (fun a ↦ Real.log (L a : ℝ))).symm
  let eP2 : Fin P2.card ≃ ↥P2 := vtxStepEquiv (r := r) σ
  let α2 : Fin P2.card → Type := fun k ↦ Fin (L (eP2 k).1)
  let μ2_fin : ∀ k : Fin P2.card, Measure (α2 k) := fun k ↦
    (@PMF.uniformFintype (α2 k) inferInstance ⟨⟨0, hL (eP2 k).1⟩⟩).toMeasure
  let _ : ∀ k, IsProbabilityMeasure (μ2_fin k) := fun _ ↦ inferInstance
  let ePi2 : (∀ k : Fin P2.card, α2 k) ≃ᵐ SubsysA2 K r L σ :=
    MeasurableEquiv.piCongrLeft (fun a : ↥P2 ↦ Fin (L a.1)) eP2
  have hmp_pi2 : MeasurePreserving ePi2 (Measure.pi μ2_fin) (subsysMu2 L hL σ) := by
    have h := measurePreserving_piCongrLeft
      (fun a : ↥P2 ↦ (@PMF.uniformFintype (Fin (L a.1)) inferInstance ⟨⟨0, hL a.1⟩⟩).toMeasure)
      eP2
    exact h
  let gHat2 : ∀ k : Fin P2.card, (∀ j : Fin P2.card, j < k → α2 j) →
      ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) → α2 k := fun k prev y ↦
    let a : SubIvaIdx K r := (eP2 k).1
    let hm_a : ∃ m : Fin K, 2 ≤ m.1 ∧ a.1.1 = σ m := by
      obtain ⟨m, hm, ha_step⟩ := (mem_txSubIvaSet_iff σ a).mp (eP2 k).2
      exact ⟨m, hm, ((mem_txStepSubIvaSet_iff σ m hm a).mp ha_step).1⟩
    let hne_t0 : a.1.1 ≠ t0 := fun heq ↦ by
      obtain ⟨m, hm, hqm⟩ := hm_a
      have hv := congrArg Fin.val (σ.injective (hqm.symm.trans heq))
      dsimp only [t0] at hv
      omega
    let hne_j0 : a.1.1 ≠ j0 := fun heq ↦ by
      obtain ⟨m, hm, hqm⟩ := hm_a
      have hv := congrArg Fin.val (σ.injective (hqm.symm.trans heq))
      dsimp only [j0] at hv
      omega
    let p_a : ↥(SubsysFSet hK σ) :=
      ⟨⟨a.1.1, hne_t0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_j0⟩⟩
    let loc : ∀ a' : {a' : SubIvaIdx K r // a.1.1 ∈ a'.1.2.2}, Fin (L a'.1) := fun a' ↦
      if ha1 : a'.1 ∈ P1 then a1 ⟨a'.1, ha1⟩
      else if ha2 : a'.1 ∈ P2 then
        let j := eP2.symm ⟨a'.1, ha2⟩
        have hlt_step : (σ.symm (eP2 j).1.1.1).1 < (σ.symm (eP2 k).1.1.1).1 := by
          have heq_j : (eP2 j).1 = a'.1 :=
            congrArg Subtype.val (eP2.apply_symm_apply ⟨a'.1, ha2⟩)
          rw [heq_j]
          exact step_lt_of_txSubIva_mem σ (eP2 k).2 ha2 a'.2
        have hjk : j < k := vtxStepEquiv_lt_of_step_lt σ hlt_step
        cast (congrArg (fun x : ↥P2 ↦ Fin (L x.1)) (eP2.apply_symm_apply ⟨a'.1, ha2⟩))
          (prev j hjk)
      else a3H.1 ⟨a'.1, ha1, ha2⟩
    code.dec a loc (fun s ↦ y.2 s p_a) a3H.2
  have hgHat2 : ∀ (k : Fin P2.card) prev, Measurable (gHat2 k prev) := by
    intro k prev
    refine ((code.measurable_dec _ _).comp (measurable_id.prodMk measurable_const)).comp ?_
    refine Measurable.of_eval fun s ↦ ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply s).comp measurable_snd)
  let Y2_slice : (∀ k : Fin P2.card, α2 k) → SubsysZTuple K n hK σ →
      ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)) :=
    fun x2 z ↦ (subsysRxJ0 hK code σ a3H (a1, ePi2 x2) z, subsysRxF hK code σ a3H (a1, ePi2 x2) z)
  have hY2_slice_meas : Measurable (Function.uncurry Y2_slice) := by
    refine measurable_from_prod_countable_right fun x2 ↦ ?_
    exact (measurable_subsysRxJ0_slice hK code σ a3H a1 (ePi2 x2)).prodMk
      (measurable_subsysRxF_slice hK code σ a3H a1 (ePi2 x2))
  have hfano2 := sum_shannonEntropyReal_le_mutualInfoRV_add_fano μ2_fin (subsysPZtot n hK σ)
    Y2_slice hY2_slice_meas gHat2 hgHat2
  have hlhs2 : (∑ k : Fin P2.card, shannonEntropyReal (μ2_fin k)) =
      ∑ a ∈ P2, Real.log (L a : ℝ) := by
    have hterm : ∀ k : Fin P2.card, shannonEntropyReal (μ2_fin k) =
        Real.log (L (eP2 k).1 : ℝ) := fun k ↦ shannonEntropyReal_uniform_fin (hL (eP2 k).1)
    simp_rw [hterm]
    rw [Equiv.sum_comp eP2 (fun a : ↥P2 ↦ Real.log (L a.1 : ℝ)), ← hsum_P2]
  have hmi2_eq :
      mutualInfoRV Prod.fst
          (fun ω : (∀ k : Fin P2.card, α2 k) × SubsysZTuple K n hK σ ↦ Y2_slice ω.1 ω.2)
          ((Measure.pi μ2_fin).prod (subsysPZtot n hK σ)) =
        mutualInfoRV Prod.fst
          (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
            (subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2, subsysRxF hK code σ a3H (a1, ω.1) ω.2))
          ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) := by
    have hmp_p2 := hmp_pi2.prod (MeasurePreserving.id (subsysPZtot n hK σ))
    have hmap : ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).map
          (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
            (ω.1, (subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2,
              subsysRxF hK code σ a3H (a1, ω.1) ω.2))) =
        (((Measure.pi μ2_fin).prod (subsysPZtot n hK σ)).map (fun ω ↦ (ω.1, Y2_slice ω.1 ω.2))).map
          (ePi2.prodCongr
            (MeasurableEquiv.refl ((Fin n → ℂ) × (Fin n → ↥(SubsysFSet hK σ) → ℂ)))) := by
      have hmA : Measurable (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
          (ω.1, (subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2,
            subsysRxF hK code σ a3H (a1, ω.1) ω.2))) :=
        measurable_fst.prodMk
          ((measurable_subsysRxJ0_a1 hK code σ a3H a1).prodMk
            (measurable_subsysRxF_a1 hK code σ a3H a1))
      have hmB : Measurable (fun ω : (∀ k : Fin P2.card, α2 k) × SubsysZTuple K n hK σ ↦
          (ω.1, Y2_slice ω.1 ω.2)) :=
        measurable_fst.prodMk hY2_slice_meas
      rw [← hmp_p2.map_eq, Measure.map_map hmA hmp_p2.measurable,
        Measure.map_map (ePi2.prodCongr (MeasurableEquiv.refl _)).measurable hmB]
      rfl
    rw [mutualInfoRV_def, mutualInfoRV_def, hmap, mutualInfo_map_prodCongr]
  have hshear2 := subsys_P2_shear_bound hK hL code σ a3H hHne a1
  have herr2_sum :
      (∑ k : Fin P2.card, ((Measure.pi μ2_fin).prod (subsysPZtot n hK σ)).real
          {ω | gHat2 k (fun j _ ↦ ω.1 j) (Y2_slice ω.1 ω.2) ≠ ω.1 k} *
          Real.log (Fintype.card (α2 k) : ℝ)) ≤
        (∑ a ∈ P2, Real.log (L a : ℝ)) *
          ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
            {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ} := by
    let φ2 : (∀ k : Fin P2.card, α2 k) × SubsysZTuple K n hK σ ≃ᵐ
        (SubsysA2 K r L σ × SubsysZTuple K n hK σ) :=
      ePi2.prodCongr (MeasurableEquiv.refl (SubsysZTuple K n hK σ))
    have hmp_φ2 : MeasurePreserving φ2 ((Measure.pi μ2_fin).prod (subsysPZtot n hK σ))
        ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) :=
      hmp_pi2.prod (MeasurePreserving.id (subsysPZtot n hK σ))
    have hE_slice_meas : MeasurableSet (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) :=
      (measurableSet_subsysErrSplit hK code σ).preimage measurable_prodMk_left
    have hslice2_meas : MeasurableSet {az : SubsysA2 K r L σ × SubsysZTuple K n hK σ |
        ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ} :=
      hE_slice_meas.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hle_term : ∀ k : Fin P2.card,
        ((Measure.pi μ2_fin).prod (subsysPZtot n hK σ)).real
            {ω | gHat2 k (fun j _ ↦ ω.1 j) (Y2_slice ω.1 ω.2) ≠ ω.1 k} ≤
          ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
            {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ} := by
      intro k
      have hsub : {ω : (∀ k : Fin P2.card, α2 k) × SubsysZTuple K n hK σ |
            gHat2 k (fun j _ ↦ ω.1 j) (Y2_slice ω.1 ω.2) ≠ ω.1 k} ⊆
          φ2 ⁻¹' {az : SubsysA2 K r L σ × SubsysZTuple K n hK σ |
            ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ} := by
        intro ω hω
        change (a3H, ((a1, ePi2 ω.1), ω.2)) ∈ subsysErrSplit hK code σ
        change (subsysFullEquiv hK L σ).symm (a3H, ((a1, ePi2 ω.1), ω.2)) ∈ subsysErrFull code
        let m := (subsysMsgEquiv hK L σ).symm (a3H.1, (a1, ePi2 ω.1))
        have hpair : (subsysFullEquiv hK L σ).symm (a3H, ((a1, ePi2 ω.1), ω.2)) =
            (m, (a3H.2, (subsysNoiseEquiv hK σ).symm ω.2)) := rfl
        rw [hpair]
        refine ⟨(eP2 k).1, ?_⟩
        have ha_not1 : (eP2 k).1 ∉ P1 := Finset.disjoint_right.mp hdisj (eP2 k).2
        have hm_k : m (eP2 k).1 = ω.1 k := by
          change subsysMsgInv hK L σ (a3H.1, (a1, ePi2 ω.1)) (eP2 k).1 = ω.1 k
          have hn1 : (eP2 k).1 ∉ SubsysP1 r hK σ := ha_not1
          have hm2 : (eP2 k).1 ∈ SubsysP2 r σ := (eP2 k).2
          rw [subsysMsgInv_apply, dite_eq_right hn1, dite_eq_left hm2]
          change (ePi2 ω.1) (eP2 k) = ω.1 k
          rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
        let loc2 : ∀ a' : {a' : SubIvaIdx K r // (eP2 k).1.1.1 ∈ a'.1.2.2}, Fin (L a'.1) :=
          fun a' ↦
            if ha1 : a'.1 ∈ P1 then a1 ⟨a'.1, ha1⟩
            else if ha2 : a'.1 ∈ P2 then
              let j := eP2.symm ⟨a'.1, ha2⟩
              cast (congrArg (fun x : ↥P2 ↦ Fin (L x.1))
                (eP2.apply_symm_apply ⟨a'.1, ha2⟩)) (ω.1 j)
            else a3H.1 ⟨a'.1, ha1, ha2⟩
        have hloc_eq :
            (fun a' : {a' : SubIvaIdx K r // (eP2 k).1.1.1 ∈ a'.1.2.2} ↦ m a'.1) = loc2 := by
          funext a'
          change subsysMsgInv hK L σ (a3H.1, (a1, ePi2 ω.1)) a'.1 = _
          dsimp only [loc2]
          rw [subsysMsgInv_apply]
          split_ifs with ha1 ha2
          · rfl
          · change (ePi2 ω.1) ⟨a'.1, ha2⟩ = _
            rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
          · rfl
        have hm_a : ∃ m₀ : Fin K, 2 ≤ m₀.1 ∧ (eP2 k).1.1.1 = σ m₀ := by
          obtain ⟨m₀, hm₀, ha_step⟩ := (mem_txSubIvaSet_iff σ (eP2 k).1).mp (eP2 k).2
          exact ⟨m₀, hm₀, ((mem_txStepSubIvaSet_iff σ m₀ hm₀ (eP2 k).1).mp ha_step).1⟩
        have hne_t0 : (eP2 k).1.1.1 ≠ t0 := fun heq ↦ by
          obtain ⟨m₀, hm₀, hqm⟩ := hm_a
          have hv := congrArg Fin.val (σ.injective (hqm.symm.trans heq))
          dsimp only [t0] at hv
          omega
        have hne_j0 : (eP2 k).1.1.1 ≠ j0 := fun heq ↦ by
          obtain ⟨m₀, hm₀, hqm⟩ := hm_a
          have hv := congrArg Fin.val (σ.injective (hqm.symm.trans heq))
          dsimp only [j0] at hv
          omega
        let p_a : ↥(SubsysFSet hK σ) :=
          ⟨⟨(eP2 k).1.1.1, hne_t0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_j0⟩⟩
        have hrx_eq : code.rxSignal (m, (a3H.2, (subsysNoiseEquiv hK σ).symm ω.2))
              (eP2 k).1.1.1 =
            fun s ↦ (Y2_slice ω.1 ω.2).2 s p_a := by
          have htx : code.txSignal (m, (a3H.2, (subsysNoiseEquiv hK σ).symm ω.2)) =
              subsysTxSig hK code σ a3H (a1, ePi2 ω.1) := funext fun t ↦ code.txSignal_apply _ t
          ext s
          rw [NonCoopSubIvaCode.rxSignal_apply, htx]
          rfl
        have hdec_eq : code.dec (eP2 k).1 (fun a' ↦ m a'.1)
              (code.rxSignal (m, (a3H.2, (subsysNoiseEquiv hK σ).symm ω.2)) (eP2 k).1.1.1)
              a3H.2 =
            gHat2 k (fun j _ ↦ ω.1 j) (Y2_slice ω.1 ω.2) := by
          rw [hloc_eq, hrx_eq]
        dsimp only
        rw [hdec_eq, hm_k]
        exact hω
      calc ((Measure.pi μ2_fin).prod (subsysPZtot n hK σ)).real
            {ω | gHat2 k (fun j _ ↦ ω.1 j) (Y2_slice ω.1 ω.2) ≠ ω.1 k}
          ≤ ((Measure.pi μ2_fin).prod (subsysPZtot n hK σ)).real
              (φ2 ⁻¹' {az : SubsysA2 K r L σ × SubsysZTuple K n hK σ |
                ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ}) :=
            measureReal_mono hsub
        _ = ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
              {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ} := by
            rw [Measure.real, Measure.real,
              hmp_φ2.measure_preimage hslice2_meas.nullMeasurableSet]
    calc ∑ k : Fin P2.card, ((Measure.pi μ2_fin).prod (subsysPZtot n hK σ)).real
            {ω | gHat2 k (fun j _ ↦ ω.1 j) (Y2_slice ω.1 ω.2) ≠ ω.1 k} *
            Real.log (Fintype.card (α2 k) : ℝ)
        ≤ ∑ k : Fin P2.card,
            ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
                {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ} *
              Real.log (Fintype.card (α2 k) : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle_term k) ?_
          refine Real.log_nonneg ?_
          dsimp [α2]
          rw [Fintype.card_fin]
          exact Nat.one_le_cast.mpr (hL (eP2 k).1)
      _ = (∑ k : Fin P2.card, Real.log (L (eP2 k).1 : ℝ)) *
            ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
              {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ} := by
          simp only [α2, Fintype.card_fin]
          rw [← Finset.mul_sum, mul_comm]
      _ = (∑ a ∈ P2, Real.log (L a : ℝ)) *
            ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
              {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ} := by
          rw [Equiv.sum_comp eP2 (fun a : ↥P2 ↦ Real.log (L a.1 : ℝ)), ← hsum_P2]
  rw [hlhs2, hmi2_eq] at hfano2
  linarith [hshear2, herr2_sum]

private lemma subsys_P2_avg_bound {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (hL : ∀ a, 1 ≤ L a) (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    (a3H : SubsysA3 K r hK L σ × ChannelRealization K n)
    (hHne : ∀ (s : Fin n) (p : OffDiagPair K), a3H.2 s p ≠ 0) :
    ∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ) ≤
      (∑ a1 : SubsysA1 K r hK L σ, (subsysMu1 hK L hL σ).real {a1} *
        (mutualInfoRV Prod.fst
          (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
            subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
          ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).toReal) +
        subsysNoiseTerm hK L σ a3H + ((SubsysP2 r σ).card : ℝ) * Real.log 2 +
        (∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ)) *
          (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
  let _ : IsProbabilityMeasure (subsysMu1 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysMu2 L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZtot n hK σ) := inferInstance
  have hprob1 : ∑ a1 : SubsysA1 K r hK L σ, (subsysMu1 hK L hL σ).real {a1} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have havg_le :
      ∑ a1 : SubsysA1 K r hK L σ,
          (subsysMu1 hK L hL σ).real {a1} * ∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ) ≤
        ∑ a1 : SubsysA1 K r hK L σ, (subsysMu1 hK L hL σ).real {a1} *
          ((mutualInfoRV Prod.fst
            (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
              subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
            ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).toReal +
            subsysNoiseTerm hK L σ a3H + ((SubsysP2 r σ).card : ℝ) * Real.log 2 +
            (∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ)) *
              ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
                {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ}) :=
    Finset.sum_le_sum fun a1 _ ↦ mul_le_mul_of_nonneg_left
      (subsys_P2_fano_shear_bound hK hL code σ a3H hHne a1) measureReal_nonneg
  have hlhs_avg :
      ∑ a1 : SubsysA1 K r hK L σ,
          (subsysMu1 hK L hL σ).real {a1} * ∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ) =
        ∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ) := by
    rw [← Finset.sum_mul, hprob1, one_mul]
  have herr_avg :
      ∑ a1 : SubsysA1 K r hK L σ, (subsysMu1 hK L hL σ).real {a1} *
          ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
            {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ} =
        (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
    let φA : (SubsysA1 K r hK L σ × (SubsysA2 K r L σ × SubsysZTuple K n hK σ)) ≃ᵐ
        ((SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ) :=
      MeasurableEquiv.prodAssoc.symm
    have hmpA : MeasurePreserving φA
        ((subsysMu1 hK L hL σ).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)))
        (subsysPRest n hK L hL σ) :=
      (measurePreserving_prodAssoc (subsysMu1 hK L hL σ) (subsysMu2 L hL σ)
        (subsysPZtot n hK σ)).symm
    have hE_slice_meas : MeasurableSet (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) :=
      (measurableSet_subsysErrSplit hK code σ).preimage measurable_prodMk_left
    have h1 : (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) =
        ((subsysMu1 hK L hL σ).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).real
          (φA ⁻¹' (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ)) := by
      rw [Measure.real, Measure.real, hmpA.measure_preimage hE_slice_meas.nullMeasurableSet]
    rw [h1, ← prod_real_eq_integral_real (subsysMu1 hK L hL σ)
      ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) (hE_slice_meas.preimage φA.measurable),
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun a1 _ ↦ ?_
    rw [smul_eq_mul]
    rfl
  have hrhs_avg :
      ∑ a1 : SubsysA1 K r hK L σ, (subsysMu1 hK L hL σ).real {a1} *
          ((mutualInfoRV Prod.fst
            (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
              subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
            ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).toReal +
            subsysNoiseTerm hK L σ a3H + ((SubsysP2 r σ).card : ℝ) * Real.log 2 +
            (∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ)) *
              ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
                {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ}) =
        (∑ a1 : SubsysA1 K r hK L σ, (subsysMu1 hK L hL σ).real {a1} *
          (mutualInfoRV Prod.fst
            (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
              subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
            ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).toReal) +
          subsysNoiseTerm hK L σ a3H + ((SubsysP2 r σ).card : ℝ) * Real.log 2 +
          (∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ)) *
            (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
    have hterm_eq :
        (∑ a1 : SubsysA1 K r hK L σ, (subsysMu1 hK L hL σ).real {a1} *
          ((∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ)) *
            ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)).real
              {az | ((a1, az.1), az.2) ∈ Prod.mk a3H ⁻¹' subsysErrSplit hK code σ})) =
          (∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ)) *
            (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
      rw [← herr_avg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a1 _ ↦ by ring
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hprob1, one_mul, hterm_eq]
  rw [hlhs_avg, hrhs_avg] at havg_le
  exact havg_le

private lemma subsys_slice_bound_ae {K r n H_max : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (hL : ∀ a, 1 ≤ L a) (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ) :
    ∀ᵐ a3H : SubsysA3 K r hK L σ × ChannelRealization K n ∂(subsysPAH n hK L hL σ μ),
      ∑ a ∈ subsysSubIvaSet σ, Real.log (L a : ℝ) ≤
        subsysIFull hK hL code σ a3H + subsysNoiseTerm hK L σ a3H +
          ((subsysSubIvaSet (r := r) σ).card : ℝ) * Real.log 2 +
          (∑ a ∈ subsysSubIvaSet σ, Real.log (L a : ℝ)) *
            (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ) := by
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let _ : IsProbabilityMeasure (subsysMu1 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysMu2 L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysMu3 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZtot n hK σ) := inferInstance
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  have hae_H : ∀ᵐ a3H : SubsysA3 K r hK L σ × ChannelRealization K n ∂(subsysPAH n hK L hL σ μ),
      ∀ (s : Fin n) (p : OffDiagPair K), ‖a3H.2 s p‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 ∧ a3H.2 s p ≠ 0 :=
    (measurePreserving_snd (μ := subsysMu3 hK L hL σ)
      (ν := channelFadingMeasure K n μ)).quasiMeasurePreserving.ae (ae_channelFading_good hμ)
  have hdisj : Disjoint (SubsysP1 r hK σ) (SubsysP2 r σ) :=
    disjoint_rxSubIvaSet_txSubIvaSet hK σ
  have hsub_union : SubsysP1 r hK σ ∪ SubsysP2 r σ = subsysSubIvaSet σ :=
    union_subsysP1_subsysP2 r hK σ
  have hsum_sub :
      ∑ a ∈ subsysSubIvaSet σ, Real.log (L a : ℝ) =
        (∑ a ∈ SubsysP1 r hK σ, Real.log (L a : ℝ)) +
          ∑ a ∈ SubsysP2 r σ, Real.log (L a : ℝ) := by
    rw [← hsub_union, Finset.sum_union hdisj]
  have hcard_sub :
      ((subsysSubIvaSet (r := r) σ).card : ℝ) =
        ((SubsysP1 r hK σ).card : ℝ) + ((SubsysP2 r σ).card : ℝ) := by
    rw [← hsub_union, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  let _ : Countable (SubsysA1 K r hK L σ) := Finite.to_countable
  let _ : Countable (SubsysA2 K r L σ) := Finite.to_countable
  let _ : SecondCountableTopology (Fin n → ℂ) := inferInstance
  let _ : MeasurableSpace.CountableOrCountablyGenerated (SubsysA1 K r hK L σ) (Fin n → ℂ) :=
    inferInstance
  let _ : MeasurableSpace.CountableOrCountablyGenerated (SubsysA2 K r L σ) (Fin n → ℂ) :=
    inferInstance
  filter_upwards [hae_H] with a3H hHgood
  have hP1_bound := subsys_P1_fano_bound hK hL code σ a3H
  have hP2_avg := subsys_P2_avg_bound hK hL code σ a3H fun s p ↦ (hHgood s p).2
  let g3 : SubsysA1 K r hK L σ → SubsysA2 K r L σ → SubsysZTuple K n hK σ → Fin n → ℂ :=
    fun a1 a2 z ↦ subsysRxJ0 hK code σ a3H (a1, a2) z
  have hmg3 : Measurable fun p : (SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ ↦
      g3 p.1.1 p.1.2 p.2 := by
    simpa only [g3, Prod.mk.eta] using measurable_subsysRxJ0_a3 hK code σ a3H
  have hchain := mutualInfoRV_prod_chain_rule (subsysMu1 hK L hL σ) (subsysMu2 L hL σ)
    (subsysPZtot n hK σ) hmg3
  dsimp only [g3] at hchain
  have hmi1_fin :
      mutualInfoRV Prod.fst
        (fun ω : SubsysA1 K r hK L σ × (SubsysA2 K r L σ × SubsysZTuple K n hK σ) ↦
          subsysRxJ0 hK code σ a3H (ω.1, ω.2.1) ω.2.2)
        ((subsysMu1 hK L hL σ).prod ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))) ≠ ∞ := by
    have hmg : Measurable (Function.uncurry
        (fun (x1 : SubsysA1 K r hK L σ) (p : SubsysA2 K r L σ × SubsysZTuple K n hK σ) ↦
          subsysRxJ0 hK code σ a3H (x1, p.1) p.2)) := by
      refine measurable_from_prod_countable_right fun x1 ↦
        measurable_from_prod_countable_right fun x2 ↦ Measurable.of_eval fun s ↦ ?_
      change Measurable (fun z : SubsysZTuple K n hK σ ↦
        subsysSigJ0 hK code σ a3H (x1, x2) s + z.1.1 s)
      exact measurable_const.add ((measurable_pi_apply s).comp (measurable_fst.comp measurable_fst))
    exact ((mutualInfoRV_prod_fst_le_ofReal_shannonEntropyReal (subsysMu1 hK L hL σ)
      ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) hmg).trans_lt ENNReal.ofReal_lt_top).ne
  have hmi2_le : ∀ a1 : SubsysA1 K r hK L σ,
      mutualInfoRV Prod.fst
        (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
          subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
        ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) ≤
        ENNReal.ofReal (shannonEntropyReal (subsysMu2 L hL σ)) := fun a1 ↦ by
    let g1 : SubsysA2 K r L σ → SubsysZTuple K n hK σ → Fin n → ℂ :=
      fun a2 z ↦ subsysRxJ0 hK code σ a3H (a1, a2) z
    have hg1 : Measurable (Function.uncurry g1) := measurable_subsysRxJ0_a1 hK code σ a3H a1
    exact mutualInfoRV_prod_fst_le_ofReal_shannonEntropyReal (g := g1)
      (subsysMu2 L hL σ) (subsysPZtot n hK σ) hg1
  have hmi2_fin : ∀ a1 : SubsysA1 K r hK L σ,
      mutualInfoRV Prod.fst
        (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
          subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
        ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) ≠ ∞ := fun a1 ↦
    ((hmi2_le a1).trans_lt ENNReal.ofReal_lt_top).ne
  have hl2_fin : (∫⁻ a1 : SubsysA1 K r hK L σ,
      mutualInfoRV Prod.fst
        (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
          subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
        ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) ∂(subsysMu1 hK L hL σ)) ≠ ∞ := by
    have hle : (∫⁻ a1 : SubsysA1 K r hK L σ,
          mutualInfoRV Prod.fst
            (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
              subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
            ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)) ∂(subsysMu1 hK L hL σ)) ≤
        ENNReal.ofReal (shannonEntropyReal (subsysMu2 L hL σ)) := by
      calc _ ≤ ∫⁻ _a1 : SubsysA1 K r hK L σ,
            ENNReal.ofReal (shannonEntropyReal (subsysMu2 L hL σ)) ∂(subsysMu1 hK L hL σ) :=
            lintegral_mono hmi2_le
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hmi_chain_real :
      subsysIFull hK hL code σ a3H =
        (mutualInfoRV Prod.fst
          (fun ω : SubsysA1 K r hK L σ × (SubsysA2 K r L σ × SubsysZTuple K n hK σ) ↦
            subsysRxJ0 hK code σ a3H (ω.1, ω.2.1) ω.2.2)
          ((subsysMu1 hK L hL σ).prod
            ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ)))).toReal +
          ∑ a1 : SubsysA1 K r hK L σ, (subsysMu1 hK L hL σ).real {a1} *
            (mutualInfoRV Prod.fst
              (fun ω : SubsysA2 K r L σ × SubsysZTuple K n hK σ ↦
                subsysRxJ0 hK code σ a3H (a1, ω.1) ω.2)
              ((subsysMu2 L hL σ).prod (subsysPZtot n hK σ))).toReal := by
    rw [subsysIFull_apply, hchain, ENNReal.toReal_add hmi1_fin hl2_fin]
    congr 1
    rw [lintegral_fintype, ENNReal.toReal_sum fun a1 _ ↦
      ENNReal.mul_ne_top (hmi2_fin a1) (measure_ne_top (subsysMu1 hK L hL σ) {a1})]
    refine Finset.sum_congr rfl fun a1 _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_comm, Measure.real]
  rw [hsum_sub, hcard_sub]
  linarith [hP1_bound, hP2_avg, hmi_chain_real]

private lemma subsys_f_j0_norm_sq_le {K r n H_max : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    {a3H : SubsysA3 K r hK L σ × ChannelRealization K n}
    (hHgood : ∀ (s : Fin n) (p : OffDiagPair K),
      ‖a3H.2 s p‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 ∧ a3H.2 s p ≠ 0)
    (a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ) (s : Fin n) :
    ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ≤
      ((K - 1 : ℕ) : ℝ) * (2 * (H_max : ℝ) ^ 2) *
        ∑ k' : {k' : Fin K // k' ≠ σ ⟨1, by omega⟩},
          ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 := by
  let j0 : Fin K := σ ⟨1, by omega⟩
  have hcard_ne_j0 : Fintype.card {k' : Fin K // k' ≠ j0} = K - 1 := by
    have heq : Fintype.card {k' : Fin K // k' ≠ j0} = (Finset.univ.erase j0).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
         fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [subsysSigJ0_apply]
  calc ‖∑ k' : {k' : Fin K // k' ≠ j0},
          a3H.2 s ⟨(j0, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2
      ≤ ((Finset.univ : Finset {k' : Fin K // k' ≠ j0}).card : ℝ) *
          ∑ k' : {k' : Fin K // k' ≠ j0},
            ‖a3H.2 s ⟨(j0, k'.1), k'.2.symm⟩ * subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 :=
        norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ _
    _ ≤ ((K - 1 : ℕ) : ℝ) * ∑ k' : {k' : Fin K // k' ≠ j0},
          (2 * (H_max : ℝ) ^ 2) * ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 := by
        rw [Finset.card_univ, hcard_ne_j0]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k' _ ↦ ?_) (Nat.cast_nonneg _)
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (hHgood s ⟨(j0, k'.1), k'.2.symm⟩).1 (sq_nonneg _)
    _ = ((K - 1 : ℕ) : ℝ) * (2 * (H_max : ℝ) ^ 2) *
          ∑ k' : {k' : Fin K // k' ≠ j0}, ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring

private lemma subsys_awgn_drop_noise_bound {α γ₂ : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace γ₂]
    (P_X : Measure α) [IsProbabilityMeasure P_X]
    (P₂ : Measure γ₂) [IsProbabilityMeasure P₂]
    {n : ℕ} (sig : α → Fin n → ℂ) {V : ℝ} (hV : 0 ≤ V) :
    let P_Z1 : Measure (Fin n → ℂ) := Measure.pi fun _ : Fin n ↦ stdComplexGaussian
    (mutualInfoRV Prod.fst (fun ω : α × ((Fin n → ℂ) × γ₂) ↦ fun s ↦ sig ω.1 s + ω.2.1 s)
      (P_X.prod (P_Z1.prod P₂))).toReal ≤
      (n : ℝ) * Real.log (1 + V) - (n : ℝ) +
        ((n : ℝ) + ∑ s : Fin n, ∫ x : α, ‖sig x s‖ ^ 2 ∂P_X) / (1 + V) := by
  intro P_Z1
  let _ : IsProbabilityMeasure stdComplexGaussian := instIsProbabilityMeasureStdComplexGaussian
  let _ : IsProbabilityMeasure P_Z1 := inferInstance
  let g : α → (Fin n → ℂ) → Fin n → ℂ := fun x z1 s ↦ sig x s + z1 s
  have hsig : Measurable sig := measurable_of_finite sig
  have hg : Measurable (Function.uncurry g) :=
    Measurable.of_eval fun s ↦
      ((measurable_pi_apply s).comp (hsig.comp measurable_fst)).add
        ((measurable_pi_apply s).comp measurable_snd)
  rw [mutualInfoRV_drop_snd_noise (g := g) P_X P_Z1 P₂ hg]
  exact mutualInfoRV_awgn_kl_bound P_X sig hV

private lemma subsys_I_full_int_le {K r n H_max : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (hL : ∀ a, 1 ≤ L a) (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ)
    {P : ℝ} (hP : code.SatisfiesPower hL μ P) :
    Integrable (subsysIFull hK hL code σ) (subsysPAH n hK L hL σ μ) ∧
      ∫ a3H, subsysIFull hK hL code σ a3H ∂(subsysPAH n hK L hL σ μ) ≤
        (n : ℝ) * Real.log (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) := by
  classical
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let _ : IsProbabilityMeasure (subsysMu1 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysMu2 L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysMu3 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPX12 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZ1 n) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZ2 n hK σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZ3 n hK σ) := inferInstance
  let _ : IsProbabilityMeasure (subsysPZtot n hK σ) := inferInstance
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  let _ : IsProbabilityMeasure (subIvaMsgMeasure L hL) :=
    isProbabilityMeasure_subIvaMsgMeasure L hL
  let _ : Countable (SubsysA1 K r hK L σ × SubsysA2 K r L σ) := Finite.to_countable
  let _ : SecondCountableTopology (Fin n → ℂ) := inferInstance
  let _ : MeasurableSpace.CountableOrCountablyGenerated
      (SubsysA1 K r hK L σ × SubsysA2 K r L σ) (Fin n → ℂ) := inferInstance
  let _ : MeasurableSpace.CountableOrCountablyGenerated
      ((SubsysA3 K r hK L σ × ChannelRealization K n) ×
        (SubsysA1 K r hK L σ × SubsysA2 K r L σ)) (Fin n → ℂ) := inferInstance
  have hI_meas : Measurable (subsysIFull hK hL code σ) := by
    refine Measurable.ennreal_toReal ?_
    exact measurable_mutualInfoRV_comp (subsysPX12 hK L hL σ) (subsysPZtot n hK σ)
      (measurable_subsysRxJ0 hK code σ)
  have hI_int : Integrable (subsysIFull hK hL code σ) (subsysPAH n hK L hL σ μ) := by
    refine Integrable.of_mem_Icc (0 : ℝ) (shannonEntropyReal (subsysPX12 hK L hL σ))
      hI_meas.aemeasurable (Filter.Eventually.of_forall fun a3H ↦ ⟨ENNReal.toReal_nonneg, ?_⟩)
    have hmg : Measurable (Function.uncurry (fun x z ↦ subsysRxJ0 hK code σ a3H x z)) :=
      measurable_subsysRxJ0_a3 hK code σ a3H
    have hle := mutualInfoRV_prod_fst_le_ofReal_shannonEntropyReal (subsysPX12 hK L hL σ)
      (subsysPZtot n hK σ) hmg
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (shannonEntropyReal_nonneg (subsysPX12 hK L hL σ)))
  refine ⟨hI_int, ?_⟩
  let t0 : Fin K := σ ⟨0, by omega⟩
  let j0 : Fin K := σ ⟨1, by omega⟩
  let e_AHX : ((SubsysA3 K r hK L σ × ChannelRealization K n) ×
        (SubsysA1 K r hK L σ × SubsysA2 K r L σ)) ≃ᵐ
      ((∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n) :=
    { toFun := fun p ↦ ((subsysMsgEquiv hK L σ).symm (p.1.1, p.2), p.1.2)
      invFun := fun q ↦
        ((((subsysMsgEquiv hK L σ) q.1).1, q.2), ((subsysMsgEquiv hK L σ) q.1).2)
      left_inv := fun ⟨⟨a3, H⟩, a12⟩ ↦ by
        dsimp only
        rw [(subsysMsgEquiv hK L σ).apply_symm_apply]
      right_inv := fun q ↦ Prod.ext ((subsysMsgEquiv hK L σ).symm_apply_apply _) rfl
      measurable_toFun :=
        ((subsysMsgEquiv hK L σ).symm.measurable.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst)
      measurable_invFun :=
        ((measurable_fst.comp ((subsysMsgEquiv hK L σ).measurable.comp measurable_fst)).prodMk
          measurable_snd).prodMk
          (measurable_snd.comp ((subsysMsgEquiv hK L σ).measurable.comp measurable_fst)) }
  have hmp_AHX : MeasurePreserving e_AHX
      ((subsysPAH n hK L hL σ μ).prod (subsysPX12 hK L hL σ))
      ((subIvaMsgMeasure L hL).prod (channelFadingMeasure K n μ)) := by
    have hmp_msg := subsysMsgEquiv_measurePreserving hK L hL σ
    have h1 := ((measurePreserving_prodAssoc (subsysMu3 hK L hL σ) (subsysPX12 hK L hL σ)
      (channelFadingMeasure K n μ)).symm.comp
      ((MeasurePreserving.id (subsysMu3 hK L hL σ)).prod
        (Measure.measurePreserving_swap (μ := channelFadingMeasure K n μ)
          (ν := subsysPX12 hK L hL σ)))).comp
      (measurePreserving_prodAssoc (subsysMu3 hK L hL σ) (channelFadingMeasure K n μ)
        (subsysPX12 hK L hL σ))
    have h2 := (hmp_msg.symm.prod (MeasurePreserving.id (channelFadingMeasure K n μ))).comp h1
    have hfn :
        (⇑((subsysMsgEquiv hK L σ).symm.prodCongr
            (MeasurableEquiv.refl (ChannelRealization K n))) ∘
          (⇑MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap) ∘
          ⇑MeasurableEquiv.prodAssoc) = e_AHX := by
      ext p <;> rfl
    refine ⟨e_AHX.measurable, ?_⟩
    rw [← hfn]
    exact h2.map_eq
  have hint_tx_prod : ∀ (t : Fin K) (s : Fin n),
      Integrable (fun p : (SubsysA3 K r hK L σ × ChannelRealization K n) ×
          (SubsysA1 K r hK L σ × SubsysA2 K r L σ) ↦
        ‖subsysTxSig hK code σ p.1 p.2 t s‖ ^ 2)
        ((subsysPAH n hK L hL σ μ).prod (subsysPX12 hK L hL σ)) := fun t s ↦ by
    have ht := integrable_channelFading_norm_sq_txSignal hL code hP t s
    exact hmp_AHX.integrable_comp_of_integrable ht.1
  have hint_tx_int : ∀ (t : Fin K) (s : Fin n),
      ∫ a3H : SubsysA3 K r hK L σ × ChannelRealization K n,
          (∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
            ‖subsysTxSig hK code σ a3H a12 t s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
          ∂(subsysPAH n hK L hL σ μ) =
        ∫ ω, ‖code.txSignal ω t s‖ ^ 2 ∂nonCoopSampleMeasure n L hL μ := fun t s ↦ by
    have ht := integrable_channelFading_norm_sq_txSignal hL code hP t s
    rw [← integral_prod _ (hint_tx_prod t s)]
    have hm_q : Measurable (fun q : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n ↦
        ‖code.enc t (fun a ↦ q.1 a.1) q.2 s‖ ^ 2) := by
      have h1 : Measurable (fun p : (∀ a : {a : SubIvaIdx K r // a.1.2.1 = t}, Fin (L a.1)) ×
            ChannelRealization K n ↦ code.enc t p.1 p.2 s) :=
        measurable_from_prod_countable_right fun own ↦
          (measurable_pi_apply s).comp (code.measurable_enc t own)
      have h2 : Measurable (fun q : (∀ a : SubIvaIdx K r, Fin (L a)) × ChannelRealization K n ↦
          ((fun (a : {a : SubIvaIdx K r // a.1.2.1 = t}) ↦ q.1 a.1), q.2)) :=
        (measurable_pi_iff.mpr fun (a : {a : SubIvaIdx K r // a.1.2.1 = t}) ↦
          (measurable_pi_apply a.1).comp measurable_fst).prodMk measurable_snd
      exact (h1.comp h2).norm.pow_const 2
    rw [← ht.2, ← hmp_AHX.map_eq, integral_map hmp_AHX.measurable.aemeasurable
      hm_q.aestronglyMeasurable]
    rfl
  let V : ℝ := 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P
  have hV_nn : 0 ≤ V := mul_nonneg (by positivity) ((code.satisfiesPower_iff hL μ P).mp hP).1
  have hI_pt_le : ∀ a3H : SubsysA3 K r hK L σ × ChannelRealization K n,
      subsysIFull hK hL code σ a3H ≤ (n : ℝ) * Real.log (1 + V) - (n : ℝ) +
        ((n : ℝ) + ∑ s : Fin n, ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
          ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ)) / (1 + V) := by
    intro a3H
    let e_Z_reassoc : SubsysZTuple K n hK σ ≃ᵐ
        ((Fin n → ℂ) ×
          ((Fin n → ↥(SubsysFSet hK σ) → ℂ) × (Fin n → {p : Fin K // p = t0} → ℂ))) :=
      MeasurableEquiv.prodAssoc
    have hmp_Zr : MeasurePreserving e_Z_reassoc (subsysPZtot n hK σ)
        ((subsysPZ1 n).prod ((subsysPZ2 n hK σ).prod (subsysPZ3 n hK σ))) :=
      measurePreserving_prodAssoc (subsysPZ1 n) (subsysPZ2 n hK σ) (subsysPZ3 n hK σ)
    let e_all : ((SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ) ≃ᵐ
        ((SubsysA1 K r hK L σ × SubsysA2 K r L σ) ×
          ((Fin n → ℂ) × ((Fin n → ↥(SubsysFSet hK σ) → ℂ) ×
            (Fin n → {p : Fin K // p = t0} → ℂ)))) :=
      (MeasurableEquiv.refl (SubsysA1 K r hK L σ × SubsysA2 K r L σ)).prodCongr e_Z_reassoc
    have hmp_all : MeasurePreserving e_all (subsysPRest n hK L hL σ)
        ((subsysPX12 hK L hL σ).prod
          ((subsysPZ1 n).prod ((subsysPZ2 n hK σ).prod (subsysPZ3 n hK σ)))) :=
      (MeasurePreserving.id (subsysPX12 hK L hL σ)).prod hmp_Zr
    have hmi1 :
        mutualInfoRV Prod.fst
            (fun ω : (SubsysA1 K r hK L σ × SubsysA2 K r L σ) × SubsysZTuple K n hK σ ↦
              subsysRxJ0 hK code σ a3H ω.1 ω.2) (subsysPRest n hK L hL σ) =
          mutualInfoRV Prod.fst
            (fun ω : (SubsysA1 K r hK L σ × SubsysA2 K r L σ) ×
                ((Fin n → ℂ) × ((Fin n → ↥(SubsysFSet hK σ) → ℂ) ×
                  (Fin n → {p : Fin K // p = t0} → ℂ))) ↦
              fun s ↦ subsysSigJ0 hK code σ a3H ω.1 s + ω.2.1 s)
            ((subsysPX12 hK L hL σ).prod
              ((subsysPZ1 n).prod ((subsysPZ2 n hK σ).prod (subsysPZ3 n hK σ)))) := by
      have hsig_m : Measurable (subsysSigJ0 hK code σ a3H) := measurable_of_finite _
      have hm_map : Measurable (fun ω : (SubsysA1 K r hK L σ × SubsysA2 K r L σ) ×
          ((Fin n → ℂ) × ((Fin n → ↥(SubsysFSet hK σ) → ℂ) ×
            (Fin n → {p : Fin K // p = t0} → ℂ))) ↦
          (ω.1, fun s ↦ subsysSigJ0 hK code σ a3H ω.1 s + ω.2.1 s)) :=
        measurable_fst.prodMk (Measurable.of_eval fun s ↦
          ((measurable_pi_apply s).comp (hsig_m.comp measurable_fst)).add
            ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)))
      have hmap :
          ((subsysPX12 hK L hL σ).prod
              ((subsysPZ1 n).prod ((subsysPZ2 n hK σ).prod (subsysPZ3 n hK σ)))).map
            (fun ω ↦ (ω.1, fun s ↦ subsysSigJ0 hK code σ a3H ω.1 s + ω.2.1 s)) =
          (subsysPRest n hK L hL σ).map
            (fun ω ↦ (ω.1, subsysRxJ0 hK code σ a3H ω.1 ω.2)) := by
        rw [← hmp_all.map_eq, Measure.map_map hm_map hmp_all.measurable]
        congr 1
      rw [mutualInfoRV_def, mutualInfoRV_def, hmap]
    rw [subsysIFull_apply, hmi1]
    exact subsys_awgn_drop_noise_bound (subsysPX12 hK L hL σ)
      ((subsysPZ2 n hK σ).prod (subsysPZ3 n hK σ)) (subsysSigJ0 hK code σ a3H) hV_nn
  have hcard_ne_j0 : Fintype.card {k' : Fin K // k' ≠ j0} = K - 1 := by
    have heq : Fintype.card {k' : Fin K // k' ≠ j0} = (Finset.univ.erase j0).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
         fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hae_H : ∀ᵐ a3H : SubsysA3 K r hK L σ × ChannelRealization K n ∂(subsysPAH n hK L hL σ μ),
      ∀ (s : Fin n) (p : OffDiagPair K), ‖a3H.2 s p‖ ^ 2 ≤ 2 * (H_max : ℝ) ^ 2 ∧ a3H.2 s p ≠ 0 :=
    (measurePreserving_snd (μ := subsysMu3 hK L hL σ)
      (ν := channelFadingMeasure K n μ)).quasiMeasurePreserving.ae (ae_channelFading_good hμ)
  have hf_j0_sq_int : ∀ s : Fin n,
      Integrable (fun a3H : SubsysA3 K r hK L σ × ChannelRealization K n ↦
        ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
          ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
        (subsysPAH n hK L hL σ μ) := fun s ↦ by
    have hdom_int : Integrable (fun a3H : SubsysA3 K r hK L σ × ChannelRealization K n ↦
        ((K - 1 : ℕ) : ℝ) * (2 * (H_max : ℝ) ^ 2) *
          ∑ k' : {k' : Fin K // k' ≠ j0},
            ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
              ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
        (subsysPAH n hK L hL σ μ) :=
      Integrable.const_mul (integrable_finsetSum Finset.univ fun k' _ ↦
        (hint_tx_prod k'.1 s).integral_prod_left) _
    have hmeas_lhs : Measurable (fun a3H : SubsysA3 K r hK L σ × ChannelRealization K n ↦
        ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
          ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ)) := by
      have heq : (fun a3H : SubsysA3 K r hK L σ × ChannelRealization K n ↦
            ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
              ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ)) =
          fun a3H ↦ ∑ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
            (subsysPX12 hK L hL σ).real {a12} * ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 := by
        ext a3H
        rw [integral_fintype Integrable.of_finite]
        simp_rw [smul_eq_mul]
      rw [heq]
      refine Finset.measurable_sum _ fun a12 _ ↦ measurable_const.mul ?_
      exact ((measurable_pi_apply s).comp ((measurable_subsysSigJ0 hK code σ).comp
        (measurable_id.prodMk measurable_const))).norm.pow_const 2
    refine Integrable.mono' hdom_int hmeas_lhs.aestronglyMeasurable ?_
    filter_upwards [hae_H] with a3H hHgood
    have hnn : 0 ≤ ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
        ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    calc ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
            ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ)
        ≤ ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
            ((K - 1 : ℕ) : ℝ) * (2 * (H_max : ℝ) ^ 2) *
              ∑ k' : {k' : Fin K // k' ≠ j0},
                ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 ∂(subsysPX12 hK L hL σ) :=
          integral_mono Integrable.of_finite Integrable.of_finite fun a12 ↦
            subsys_f_j0_norm_sq_le hK code σ hHgood a12 s
      _ = ((K - 1 : ℕ) : ℝ) * (2 * (H_max : ℝ) ^ 2) *
            ∑ k' : {k' : Fin K // k' ≠ j0},
              ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
                ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 ∂(subsysPX12 hK L hL σ) := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hf_j0_pow_int_le :
      (∑ s : Fin n, ∫ a3H : SubsysA3 K r hK L σ × ChannelRealization K n,
          (∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
            ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
          ∂(subsysPAH n hK L hL σ μ)) ≤ (n : ℝ) * V := by
    have hkm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    have hpt_s : ∀ s : Fin n,
        ∫ a3H : SubsysA3 K r hK L σ × ChannelRealization K n,
            (∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
              ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
            ∂(subsysPAH n hK L hL σ μ) ≤
          ((K : ℝ) - 1) * (2 * (H_max : ℝ) ^ 2) *
            ∑ k' : {k' : Fin K // k' ≠ j0},
              ∫ ω, ‖code.txSignal ω k'.1 s‖ ^ 2 ∂nonCoopSampleMeasure n L hL μ := fun s ↦ by
      have hdom_int : Integrable (fun a3H : SubsysA3 K r hK L σ × ChannelRealization K n ↦
          ((K - 1 : ℕ) : ℝ) * (2 * (H_max : ℝ) ^ 2) *
            ∑ k' : {k' : Fin K // k' ≠ j0},
              ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
                ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
          (subsysPAH n hK L hL σ μ) :=
        Integrable.const_mul (integrable_finsetSum Finset.univ fun k' _ ↦
          (hint_tx_prod k'.1 s).integral_prod_left) _
      have hle_ae : ∀ᵐ a3H : SubsysA3 K r hK L σ × ChannelRealization K n
          ∂(subsysPAH n hK L hL σ μ),
          ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
            ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ) ≤
          ((K - 1 : ℕ) : ℝ) * (2 * (H_max : ℝ) ^ 2) *
            ∑ k' : {k' : Fin K // k' ≠ j0},
              ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
                ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 ∂(subsysPX12 hK L hL σ) := by
        filter_upwards [hae_H] with a3H hHgood
        calc ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
                ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ)
            ≤ ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
                ((K - 1 : ℕ) : ℝ) * (2 * (H_max : ℝ) ^ 2) *
                  ∑ k' : {k' : Fin K // k' ≠ j0},
                    ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 ∂(subsysPX12 hK L hL σ) :=
              integral_mono Integrable.of_finite Integrable.of_finite fun a12 ↦
                subsys_f_j0_norm_sq_le hK code σ hHgood a12 s
          _ = ((K - 1 : ℕ) : ℝ) * (2 * (H_max : ℝ) ^ 2) *
                ∑ k' : {k' : Fin K // k' ≠ j0},
                  ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
                    ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 ∂(subsysPX12 hK L hL σ) := by
              rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      calc ∫ a3H : SubsysA3 K r hK L σ × ChannelRealization K n,
              (∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
                ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
              ∂(subsysPAH n hK L hL σ μ)
          ≤ ∫ a3H : SubsysA3 K r hK L σ × ChannelRealization K n,
              ((K - 1 : ℕ) : ℝ) * (2 * (H_max : ℝ) ^ 2) *
                ∑ k' : {k' : Fin K // k' ≠ j0},
                  ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
                    ‖subsysTxSig hK code σ a3H a12 k'.1 s‖ ^ 2 ∂(subsysPX12 hK L hL σ)
              ∂(subsysPAH n hK L hL σ μ) :=
            integral_mono_ae (hf_j0_sq_int s) hdom_int hle_ae
        _ = ((K : ℝ) - 1) * (2 * (H_max : ℝ) ^ 2) *
              ∑ k' : {k' : Fin K // k' ≠ j0},
                ∫ ω, ‖code.txSignal ω k'.1 s‖ ^ 2 ∂nonCoopSampleMeasure n L hL μ := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun k' _ ↦
              (hint_tx_prod k'.1 s).integral_prod_left, hkm1]
            simp_rw [hint_tx_int]
    calc ∑ s : Fin n, ∫ a3H : SubsysA3 K r hK L σ × ChannelRealization K n,
            (∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
              ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
            ∂(subsysPAH n hK L hL σ μ)
        ≤ ∑ s : Fin n, ((K : ℝ) - 1) * (2 * (H_max : ℝ) ^ 2) *
            ∑ k' : {k' : Fin K // k' ≠ j0},
              ∫ ω, ‖code.txSignal ω k'.1 s‖ ^ 2 ∂nonCoopSampleMeasure n L hL μ :=
          Finset.sum_le_sum fun s _ ↦ hpt_s s
      _ = ((K : ℝ) - 1) * (2 * (H_max : ℝ) ^ 2) *
            ∑ k' : {k' : Fin K // k' ≠ j0}, ∑ s : Fin n,
              ∫ ω, ‖code.txSignal ω k'.1 s‖ ^ 2 ∂nonCoopSampleMeasure n L hL μ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ((K : ℝ) - 1) * (2 * (H_max : ℝ) ^ 2) *
            ∑ _k' : {k' : Fin K // k' ≠ j0}, (n : ℝ) * P := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k' _ ↦ (code.satisfiesPower_iff hL μ P).mp hP |>.2.2 k'.1) ?_
          have : (2 : ℝ) ≤ K := by exact_mod_cast hK
          have : 0 ≤ (K : ℝ) - 1 := by linarith
          positivity
      _ = (n : ℝ) * V := by
          rw [Finset.sum_const, Finset.card_univ, hcard_ne_j0, nsmul_eq_mul, hkm1]
          dsimp only [V]
          ring
  let G : (SubsysA3 K r hK L σ × ChannelRealization K n) → ℝ := fun a3H ↦
    (n : ℝ) * Real.log (1 + V) - (n : ℝ) +
      ((n : ℝ) + ∑ s : Fin n, ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
        ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ)) / (1 + V)
  have hG_int : Integrable G (subsysPAH n hK L hL σ μ) :=
    (integrable_const _).add
      (((integrable_const _).add
        (integrable_finsetSum Finset.univ fun s _ ↦ hf_j0_sq_int s)).div_const (1 + V))
  have hc_pos : 0 < 1 + V := by linarith
  have hlin_G : ∫ a3H, G a3H ∂(subsysPAH n hK L hL σ μ) =
      (n : ℝ) * Real.log (1 + V) - (n : ℝ) +
        ((n : ℝ) + ∑ s : Fin n,
          ∫ a3H, (∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
            ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
            ∂(subsysPAH n hK L hL σ μ)) / (1 + V) := by
    let fsum : (SubsysA3 K r hK L σ × ChannelRealization K n) → ℝ := fun a3H ↦
      ∑ s : Fin n, ∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
        ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ)
    have hfsum_int : Integrable fsum (subsysPAH n hK L hL σ μ) :=
      integrable_finsetSum Finset.univ fun s _ ↦ hf_j0_sq_int s
    have hfsum_eq : ∫ a3H, fsum a3H ∂(subsysPAH n hK L hL σ μ) =
        ∑ s : Fin n, ∫ a3H, (∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
          ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
          ∂(subsysPAH n hK L hL σ μ) :=
      integral_finsetSum Finset.univ fun s _ ↦ hf_j0_sq_int s
    have hnum_int : Integrable (fun a3H ↦ (n : ℝ) + fsum a3H) (subsysPAH n hK L hL σ μ) :=
      (integrable_const _).add hfsum_int
    have hnum_eq : ∫ a3H, ((n : ℝ) + fsum a3H) ∂(subsysPAH n hK L hL σ μ) =
        (n : ℝ) + ∫ a3H, fsum a3H ∂(subsysPAH n hK L hL σ μ) := by
      have h1 := integral_add (integrable_const (n : ℝ) (μ := subsysPAH n hK L hL σ μ)) hfsum_int
      simpa only [Pi.add_apply, integral_const, probReal_univ, one_smul] using h1
    have hdiv_eq : ∫ a3H, ((n : ℝ) + fsum a3H) / (1 + V) ∂(subsysPAH n hK L hL σ μ) =
        ((n : ℝ) + ∫ a3H, fsum a3H ∂(subsysPAH n hK L hL σ μ)) / (1 + V) := by
      rw [integral_div, hnum_eq]
    have hG_eq : ∫ a3H, G a3H ∂(subsysPAH n hK L hL σ μ) =
        ((n : ℝ) * Real.log (1 + V) - (n : ℝ)) +
          ∫ a3H, ((n : ℝ) + fsum a3H) / (1 + V) ∂(subsysPAH n hK L hL σ μ) := by
      have h2 := integral_add
        (integrable_const ((n : ℝ) * Real.log (1 + V) - (n : ℝ)) (μ := subsysPAH n hK L hL σ μ))
        (hnum_int.div_const (1 + V))
      simpa only [G, fsum, Pi.add_apply, integral_const, probReal_univ, one_smul] using h2
    rw [hG_eq, hdiv_eq, hfsum_eq]
  calc ∫ a3H, subsysIFull hK hL code σ a3H ∂(subsysPAH n hK L hL σ μ)
      ≤ ∫ a3H, G a3H ∂(subsysPAH n hK L hL σ μ) := integral_mono hI_int hG_int hI_pt_le
    _ = (n : ℝ) * Real.log (1 + V) - (n : ℝ) +
          ((n : ℝ) + ∑ s : Fin n,
            ∫ a3H, (∫ a12 : SubsysA1 K r hK L σ × SubsysA2 K r L σ,
              ‖subsysSigJ0 hK code σ a3H a12 s‖ ^ 2 ∂(subsysPX12 hK L hL σ))
              ∂(subsysPAH n hK L hL σ μ)) / (1 + V) := hlin_G
    _ ≤ (n : ℝ) * Real.log (1 + V) - (n : ℝ) + ((n : ℝ) + (n : ℝ) * V) / (1 + V) :=
          add_le_add le_rfl
            (div_le_div_of_nonneg_right (add_le_add le_rfl hf_j0_pow_int_le) hc_pos.le)
    _ = (n : ℝ) * Real.log (1 + V) := by
          have heq : ((n : ℝ) + (n : ℝ) * V) / (1 + V) = (n : ℝ) := by
            field_simp [hc_pos.ne']
          linarith

/-- **Single-block subsystem Fano/noise-alignment bound** (Section V, Lemma 2 proof):
for any `NonCoopSubIvaCode`, permutation $\sigma \in \mathfrak{S}_{\mathsf{K}}$, and bounded fading
law `IsBoundedFadingLaw H_max μ`,
$$\sum_{a \in \mathcal{V}(\sigma)} \log(L_a) \le n \log(1 + 2(\mathsf{K}-1)^2 \mathsf{H}_{\max}^2
\mathsf{P}) + n C_{\mu, \mathsf{K}} + |\mathcal{V}(\sigma)| \log 2 +
p_{\mathrm{err}} \sum_{a \in \mathcal{V}(\sigma)} \log(L_a).$$ -/
theorem sum_subsysSubIvaSet_log_le {K r n : ℕ} (hK : 2 ≤ K) {L : SubIvaIdx K r → ℕ}
    (hL : ∀ a, 1 ≤ L a) (code : NonCoopSubIvaCode K r n L) (σ : Equiv.Perm (Fin K))
    {H_max : ℕ} {μ : Measure ℝ} (hμ : IsBoundedFadingLaw H_max μ)
    {P : ℝ} (hP : code.SatisfiesPower hL μ P) :
    ∑ a ∈ subsysSubIvaSet σ, Real.log (L a : ℝ) ≤
      (n : ℝ) * Real.log (1 + 2 * ((K : ℝ) - 1) ^ 2 * (H_max : ℝ) ^ 2 * P) +
        (n : ℝ) * fadingNoiseConst H_max K μ +
        ((subsysSubIvaSet (r := r) σ).card : ℝ) * Real.log 2 +
        (∑ a ∈ subsysSubIvaSet σ, Real.log (L a : ℝ)) * code.errorProb hL μ := by
  classical
  let _ : IsProbabilityMeasure μ := hμ.isProb
  let _ : IsProbabilityMeasure (subsysMu3 hK L hL σ) := inferInstance
  let _ : IsProbabilityMeasure (channelFadingMeasure K n μ) :=
    isProbabilityMeasure_channelFadingMeasure K n
  let t0 : Fin K := σ ⟨0, by omega⟩
  let j0 : Fin K := σ ⟨1, by omega⟩
  have hjt : j0 ≠ t0 := fun h ↦ by
    have hv := congrArg Fin.val (σ.injective h); dsimp only at hv; omega
  obtain ⟨herr_int, herr_slice_int⟩ := subsysErrSplit_integral hK hL code σ μ
  obtain ⟨hI_int, hI_int_le⟩ := subsys_I_full_int_le hK hL code σ hμ hP
  have hnoise_pair := integrable_and_integral_log_sum_norm_sq_div_le (n := n) hμ j0 t0 hjt
    (SubsysFSet hK σ)
  have hnoise_int : Integrable (subsysNoiseTerm hK L σ) (subsysPAH n hK L hL σ μ) :=
    (measurePreserving_snd (μ := subsysMu3 hK L hL σ)
      (ν := channelFadingMeasure K n μ)).integrable_comp_of_integrable hnoise_pair.1
  have hnoise_int_le :
      ∫ a3H, subsysNoiseTerm hK L σ a3H ∂(subsysPAH n hK L hL σ μ) ≤
        (n : ℝ) * fadingNoiseConst H_max K μ := by
    let fH : ChannelRealization K n → ℝ := fun H ↦
      ∑ s : Fin n, Real.log (1 + ∑ p ∈ SubsysFSet hK σ,
        ‖H s ⟨(p.1, t0), p.2⟩‖ ^ 2 / ‖H s ⟨(j0, t0), hjt⟩‖ ^ 2)
    have hint_prod : Integrable (fun a3H : SubsysA3 K r hK L σ × ChannelRealization K n ↦ fH a3H.2)
        ((subsysMu3 hK L hL σ).prod (channelFadingMeasure K n μ)) :=
      hnoise_int
    have hprod_eq :
        ∫ a3H : SubsysA3 K r hK L σ × ChannelRealization K n, fH a3H.2
          ∂((subsysMu3 hK L hL σ).prod (channelFadingMeasure K n μ)) =
          ∫ H : ChannelRealization K n, fH H ∂(channelFadingMeasure K n μ) := by
      rw [integral_prod (fun a3H ↦ fH a3H.2) hint_prod]
      dsimp only
      rw [integral_const, probReal_univ, one_smul]
    change ∫ a3H : SubsysA3 K r hK L σ × ChannelRealization K n, fH a3H.2
      ∂((subsysMu3 hK L hL σ).prod (channelFadingMeasure K n μ)) ≤ _
    rw [hprod_eq]
    exact hnoise_pair.2
  let RHS : (SubsysA3 K r hK L σ × ChannelRealization K n) → ℝ := fun a3H ↦
    subsysIFull hK hL code σ a3H + subsysNoiseTerm hK L σ a3H +
      ((subsysSubIvaSet (r := r) σ).card : ℝ) * Real.log 2 +
      (∑ a ∈ subsysSubIvaSet σ, Real.log (L a : ℝ)) *
        (subsysPRest n hK L hL σ).real (Prod.mk a3H ⁻¹' subsysErrSplit hK code σ)
  have hRHS_int : Integrable RHS (subsysPAH n hK L hL σ μ) :=
    ((hI_int.add hnoise_int).add (integrable_const _)).add (herr_slice_int.const_mul _)
  have hint_mono := integral_mono_ae (integrable_const _) hRHS_int
    (subsys_slice_bound_ae hK hL code σ hμ)
  have hLHS_eq : ∫ _a3H : SubsysA3 K r hK L σ × ChannelRealization K n,
      ∑ a ∈ subsysSubIvaSet σ, Real.log (L a : ℝ) ∂(subsysPAH n hK L hL σ μ) =
      ∑ a ∈ subsysSubIvaSet σ, Real.log (L a : ℝ) := by
    rw [integral_const, probReal_univ, one_smul]
  have hRHS_eq : ∫ a3H, RHS a3H ∂(subsysPAH n hK L hL σ μ) =
      (∫ a3H, subsysIFull hK hL code σ a3H ∂(subsysPAH n hK L hL σ μ)) +
        (∫ a3H, subsysNoiseTerm hK L σ a3H ∂(subsysPAH n hK L hL σ μ)) +
        ((subsysSubIvaSet (r := r) σ).card : ℝ) * Real.log 2 +
        (∑ a ∈ subsysSubIvaSet σ, Real.log (L a : ℝ)) * code.errorProb hL μ := by
    dsimp only [RHS]
    have hint1 : Integrable (fun a3H ↦ subsysIFull hK hL code σ a3H +
        subsysNoiseTerm hK L σ a3H) (subsysPAH n hK L hL σ μ) := hI_int.add hnoise_int
    have hint2 : Integrable (fun a3H ↦ subsysIFull hK hL code σ a3H +
        subsysNoiseTerm hK L σ a3H + ((subsysSubIvaSet (r := r) σ).card : ℝ) * Real.log 2)
        (subsysPAH n hK L hL σ μ) := hint1.add (integrable_const _)
    have heq1 := integral_add hI_int hnoise_int
    have heq2 := integral_add hint1
      (integrable_const (((subsysSubIvaSet (r := r) σ).card : ℝ) * Real.log 2))
    have heq3 := integral_add hint2
      (herr_slice_int.const_mul (∑ a ∈ subsysSubIvaSet σ, Real.log (L a : ℝ)))
    rw [heq3, heq2, heq1, integral_const, probReal_univ, one_smul, integral_const_mul, herr_int]
  rw [hLHS_eq, hRHS_eq] at hint_mono
  linarith [hI_int_le, hnoise_int_le]

end Papers.arxiv_2601_11844
