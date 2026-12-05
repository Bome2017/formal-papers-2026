module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sheldy Ombrosi and Guillermo Rey,
"Improved weighted bounds for the strong maximal function", arXiv:2609.17246v1,
https://arxiv.org/abs/2609.17246. Original paper copyright (c) 2026 Sheldy Ombrosi and
Guillermo Rey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_17246.DyadicTwoDimWeak
public import Papers.arxiv_2609_17246.IteratedPairBounds

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Dyadic Strong Maximal Bounds (Corollaries 2.8 & 2.9)

This module formalizes Corollaries 2.8 and 2.9 of Ombrosi–Rey (`arXiv:2609.17246v1`, Section 2):

1. **All-dimension dyadic strong-type bound (`\label{strong:dyadic:all_dims}`, Corollary 2.8)**:
   domination of `dyadicStrongMaximal 𝒟 f` by `iteratedPairDyadicMaximal` yields
   `‖M_{ℛ_d}‖_{L^p(w) → L^p(w)} ≲_{p, d} [w]_{A_p(ℛ_d)}^α` with
   `α = d / (p - 1) - ⌊d / 2⌋ / (2p(p - 1))`.
2. **All-dimension dyadic weak-type bound (`\label{weak:dyadic:all_dims}`, Corollary 2.9)**:
   placing one two-dimensional maximal operator outermost with the weak-type bound
   (`rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le`) and applying strong-type bounds to the
   remaining `d - 2` coordinates yields
   `‖M_{ℛ_d}‖_{L^p(w) → L^{p, ∞}(w)} ≲_{p, d} [w]_{A_p(ℛ_d)}^β` with
   `β = 1 / p + (d - 1) / (p - 1) - ⌊d / 2⌋ / (2p(p - 1))`.

## Main declarations

* `Papers.arxiv_2609_17246.eLpNorm_dyadicStrongMaximal_allDims_le`: Corollary 2.8.
* `Papers.arxiv_2609_17246.weakDyadicAllDimsConst`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_lt_dyadicStrongMaximal_allDims_le`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_le_dyadicStrongMaximal_allDims_le`,
  `Papers.arxiv_2609_17246.eLorentzNorm_dyadicStrongMaximal_allDims_le`: Corollary 2.9.

## Source correspondence

* `\label{strong:dyadic:all_dims}` (`arXiv:2609.17246v1`, Section 2, Corollary 2.8):
  `Papers.arxiv_2609_17246.strongAllDimsExponent`,
  `Papers.arxiv_2609_17246.eLpNorm_dyadicStrongMaximal_allDims_le`.
* `\label{weak:dyadic:all_dims}` (`arXiv:2609.17246v1`, Section 2, Corollary 2.9):
  `Papers.arxiv_2609_17246.weakAllDimsExponent`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_lt_dyadicStrongMaximal_allDims_le`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_le_dyadicStrongMaximal_allDims_le`,
  `Papers.arxiv_2609_17246.eLorentzNorm_dyadicStrongMaximal_allDims_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_17246

section Helpers

private lemma measurable_comp_idx_weak {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] {m : α → ι} (hm : Measurable m)
    {ψ : ι → α → ℝ≥0∞} (hψ : ∀ k, Measurable (ψ k)) :
    Measurable fun x ↦ ψ (m x) x := by
  have heq : (fun x ↦ ψ (m x) x) = fun x ↦ ∑' k : ι, (m ⁻¹' {k}).indicator (ψ k) x := by
    ext x
    rw [tsum_eq_single (m x)]
    · simp
    · intro k hk
      simp [Ne.symm hk]
  rw [heq]
  exact Measurable.tsum fun k ↦ (hψ k).indicator (hm (measurableSet_singleton k))

private lemma measurable_iteratedPairDyadicMaximal_param_weak {α : Type*} [MeasurableSpace α] :
    ∀ {d : ℕ} (𝒟 : Fin d → DyadicGrid) {g : α × (Fin d → ℝ) → ℝ≥0∞},
      Measurable g → Measurable fun p : α × (Fin d → ℝ) ↦
        iteratedPairDyadicMaximal 𝒟 (fun y ↦ g (p.1, y)) p.2
  | 0, _, _, hg => by
    simp only [iteratedPairDyadicMaximal_zero]
    exact hg
  | 1, 𝒟, g, hg => by
    simp only [iteratedPairDyadicMaximal_one, dyadicStrongMaximal_def]
    refine Measurable.iSup (ι := Fin 1 → ℤ) fun k ↦ ?_
    have hm : Measurable fun p : α × (Fin 1 → ℝ) ↦
        fun i : Fin 1 ↦ (𝒟 i).index (k i) (p.2 i) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      refine (measurable_to_countable' fun m ↦ ?_).comp
        ((measurable_pi_apply i).comp measurable_snd)
      rw [show (𝒟 i).index (k i) ⁻¹' {m} = (𝒟 i).interval (k i) m from
        Set.ext fun _ ↦ (𝒟 i).mem_interval_iff.symm]
      exact (𝒟 i).measurableSet_interval (k i) m
    refine measurable_comp_idx_weak
      (ψ := fun m (p : α × (Fin 1 → ℝ)) ↦ ⨍⁻ y in dyadicRect 𝒟 k m, ‖g (p.1, y)‖ₑ ∂volume)
      hm fun m ↦ ?_
    simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
    refine Measurable.const_mul ?_ _
    exact Measurable.lintegral_prod_right'
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  | d + 2, 𝒟, g, hg => by
    simp only [iteratedPairDyadicMaximal_succ_succ]
    have hcomp_eq : (fun r : (α × (Fin 2 → ℝ)) × (Fin d → ℝ) ↦
        g (r.1.1, Fin.cons (r.1.2 0) (Fin.cons (r.1.2 1) r.2))) =
        fun r ↦ g (r.1.1, (piFinTwoProdEquiv d).symm (r.1.2, r.2)) := by
      ext r
      rw [piFinTwoProdEquiv_symm_apply]
    have hcomp : Measurable fun r : (α × (Fin 2 → ℝ)) × (Fin d → ℝ) ↦
        g (r.1.1, Fin.cons (r.1.2 0) (Fin.cons (r.1.2 1) r.2)) := by
      rw [hcomp_eq]
      exact hg.comp ((measurable_fst.comp measurable_fst).prodMk
        ((piFinTwoProdEquiv d).symm.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hinner : Measurable fun q : α × (Fin 2 → ℝ) × (Fin d → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ g (q.1, Fin.cons (q.2.1 0) (Fin.cons (q.2.1 1) y))) q.2.2 :=
      (measurable_iteratedPairDyadicMaximal_param_weak (Fin.tail (Fin.tail 𝒟)) hcomp).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    simp only [dyadicStrongMaximal_def]
    refine Measurable.iSup (ι := Fin 2 → ℤ) fun k ↦ ?_
    have hm : Measurable fun p : α × (Fin (d + 2) → ℝ) ↦
        fun a : Fin 2 ↦ (![𝒟 0, 𝒟 1] a).index (k a) (![p.2 0, p.2 1] a) := by
      refine measurable_pi_iff.mpr fun a ↦ ?_
      fin_cases a
      · simp only [Matrix.cons_val_zero, Fin.zero_eta]
        refine (measurable_to_countable' fun m ↦ ?_).comp
          ((measurable_pi_apply (0 : Fin (d + 2))).comp measurable_snd)
        rw [show (𝒟 0).index (k 0) ⁻¹' {m} = (𝒟 0).interval (k 0) m from
          Set.ext fun _ ↦ (𝒟 0).mem_interval_iff.symm]
        exact (𝒟 0).measurableSet_interval (k 0) m
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
        refine (measurable_to_countable' fun m ↦ ?_).comp
          ((measurable_pi_apply (1 : Fin (d + 2))).comp measurable_snd)
        rw [show (𝒟 1).index (k 1) ⁻¹' {m} = (𝒟 1).interval (k 1) m from
          Set.ext fun _ ↦ (𝒟 1).mem_interval_iff.symm]
        exact (𝒟 1).measurableSet_interval (k 1) m
    refine measurable_comp_idx_weak
      (ψ := fun m (p : α × (Fin (d + 2) → ℝ)) ↦
        ⨍⁻ z in dyadicRect ![𝒟 0, 𝒟 1] k m,
          ‖iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin d → ℝ ↦ g (p.1, Fin.cons (z 0) (Fin.cons (z 1) y)))
            (Fin.tail (Fin.tail p.2))‖ₑ ∂volume) hm fun m ↦ ?_
    simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
    refine Measurable.const_mul ?_ _
    have hjoint_eq : (fun q : (α × (Fin (d + 2) → ℝ)) × (Fin 2 → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ g (q.1.1, Fin.cons (q.2 0) (Fin.cons (q.2 1) y)))
          (Fin.tail (Fin.tail q.1.2))) =
        fun q ↦ iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ g (q.1.1, Fin.cons (q.2 0) (Fin.cons (q.2 1) y)))
          ((piFinTwoProdEquiv d (q.1.2)).2) := by
      ext q
      rw [piFinTwoProdEquiv_apply]
    have hjoint : Measurable fun q : (α × (Fin (d + 2) → ℝ)) × (Fin 2 → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ g (q.1.1, Fin.cons (q.2 0) (Fin.cons (q.2 1) y)))
          (Fin.tail (Fin.tail q.1.2)) := by
      rw [hjoint_eq]
      exact hinner.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk
          ((measurable_snd.comp (piFinTwoProdEquiv d).measurable).comp
            (measurable_snd.comp measurable_fst))))
    exact Measurable.lintegral_prod_right' hjoint

private lemma exists_measurable_le_dyadicRect_all {d : ℕ} (𝒟 : Fin d → DyadicGrid)
    (φ : (Fin d → ℝ) → ℝ≥0∞) :
    ∃ ψ : (Fin d → ℝ) → ℝ≥0∞, Measurable ψ ∧ (∀ x, ψ x ≤ φ x) ∧
      ∀ k m : Fin d → ℤ,
        ∫⁻ y in dyadicRect 𝒟 k m, ψ y ∂volume = ∫⁻ y in dyadicRect 𝒟 k m, φ y ∂volume := by
  have hex : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
      ∃ u : (Fin d → ℝ) → ℝ≥0∞, Measurable u ∧ u ≤ φ ∧
        ∫⁻ y in dyadicRect 𝒟 p.1 p.2, u y ∂volume =
          ∫⁻ y in dyadicRect 𝒟 p.1 p.2, φ y ∂volume := by
    intro p
    obtain ⟨u, hum, hule, hueq⟩ :=
      exists_measurable_le_lintegral_eq (volume.restrict (dyadicRect 𝒟 p.1 p.2)) φ
    exact ⟨u, hum, hule, hueq.symm⟩
  choose u hum hule hueq using hex
  let ψ : (Fin d → ℝ) → ℝ≥0∞ :=
    fun x ↦ ⨆ p : (Fin d → ℤ) × (Fin d → ℤ), (dyadicRect 𝒟 p.1 p.2).indicator (u p) x
  refine ⟨ψ, ?_, fun x ↦ ?_, fun k m ↦ ?_⟩
  · exact Measurable.iSup (ι := (Fin d → ℤ) × (Fin d → ℤ)) fun p ↦
      (hum p).indicator (measurableSet_dyadicRect 𝒟 p.1 p.2)
  · refine iSup_le fun p ↦ ?_
    by_cases hx : x ∈ dyadicRect 𝒟 p.1 p.2
    · rw [Set.indicator_of_mem hx]
      exact hule p x
    · simp [hx]
  · refine le_antisymm ?_ ?_
    · refine lintegral_mono fun y ↦ iSup_le fun p ↦ ?_
      by_cases hy : y ∈ dyadicRect 𝒟 p.1 p.2
      · rw [Set.indicator_of_mem hy]
        exact hule p y
      · simp [hy]
    · rw [← hueq (k, m)]
      refine lintegral_mono_ae
        ((ae_restrict_mem (measurableSet_dyadicRect 𝒟 k m)).mono fun y hy ↦ ?_)
      calc u (k, m) y = (dyadicRect 𝒟 k m).indicator (u (k, m)) y :=
            (Set.indicator_of_mem hy (u (k, m))).symm
        _ ≤ ψ y := le_iSup (fun p ↦ (dyadicRect 𝒟 p.1 p.2).indicator (u p) y) (k, m)

end Helpers

/-! ### 1. All-Dimension Dyadic Strong-Type Bound (Corollary 2.8) -/

section AllDimsStrong

/-- **Corollary 2.8 (`\label{strong:dyadic:all_dims}`, `arXiv:2609.17246v1`, Section 2).**
For every dimension `d : ℕ`, `1 < p`, product dyadic grid `𝒟 : Fin d → DyadicGrid`,
`w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 p`, and `f : (Fin d → ℝ) → F`
(`NormedAddCommGroup F`),
`eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w) ≤
ENNReal.ofReal (iteratedPairStrongConst d p) *
dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent d p *
eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)`. -/
theorem eLpNorm_dyadicStrongMaximal_allDims_le {d : ℕ} (𝒟 : Fin d → DyadicGrid)
    {p : ℝ} (hp : 1 < p) {w : (Fin d → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {F : Type*} [NormedAddCommGroup F] (f : (Fin d → ℝ) → F) :
    eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w) ≤
      ENNReal.ofReal (iteratedPairStrongConst d p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent d p *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  classical
  let ν : Measure (Fin d → ℝ) := volume.withDensity w
  by_cases hf : AEStronglyMeasurable f ν
  · have hp_pos : 0 < p := zero_lt_one.trans hp
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    have hf_mu : f =ᵐ[volume] hf.mk f :=
      ae_of_ae_withDensity_all hw.1 (hw.2.1.mono fun _ h ↦ h.1) hf.ae_eq_mk
    have hg_meas : Measurable fun y : Fin d → ℝ ↦ ‖hf.mk f y‖ₑ :=
      hf.stronglyMeasurable_mk.eNorm
    let N : Set (Fin d → ℝ) := toMeasurable volume {x | f x ≠ hf.mk f x}
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN0 : volume N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hf_mu
    let g_hi : (Fin d → ℝ) → ℝ≥0∞ := fun y ↦ if y ∈ N then ∞ else ‖hf.mk f y‖ₑ
    have hg_hi_meas : Measurable g_hi := Measurable.ite hNm measurable_const hg_meas
    have hle_hi : ∀ y : Fin d → ℝ, ‖f y‖ₑ ≤ g_hi y := by
      intro y
      dsimp [g_hi]
      split_ifs with hy
      · exact le_top
      · have hy_eq : f y = hf.mk f y := by
          by_contra hne
          exact hy (subset_toMeasurable _ _ hne)
        simp [hy_eq]
    have hpt_le : ∀ x : Fin d → ℝ,
        dyadicStrongMaximal 𝒟 f x ≤ iteratedPairDyadicMaximal 𝒟 g_hi x := fun x ↦
      (dyadicStrongMaximal_le_iteratedPairDyadicMaximal 𝒟 f x).trans
        (iteratedPairDyadicMaximal_mono 𝒟 hle_hi x)
    have hM_le :
        eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) ν ≤
          eLpNorm (iteratedPairDyadicMaximal 𝒟 g_hi) (ENNReal.ofReal p) ν := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          ((measurable_dyadicStrongMaximal 𝒟 f).aemeasurable.mono_ac
            (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          ((measurable_iteratedPairDyadicMaximal 𝒟 hg_hi_meas).aemeasurable.mono_ac
            (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le]
      simp only [eNorm_eq_self]
      exact ENNReal.rpow_le_rpow
        (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt_le x) hp_pos.le) (by positivity)
    have hnorm_f : eLpNorm g_hi (ENNReal.ofReal p) ν = eLpNorm f (ENNReal.ofReal p) ν := by
      have hN_ν : ∀ᵐ y ∂ν, y ∉ N := by
        rw [ae_iff]
        convert withDensity_absolutelyContinuous _ _ hN0 using 2
        ext y
        simp
      have hg_hi_ae : ∀ᵐ y ∂ν, g_hi y = ‖f y‖ₑ := by
        filter_upwards [hN_ν, hf.ae_eq_mk] with y hyN hy_mk
        simp only [g_hi, hyN, ↓reduceIte, hy_mk]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (hg_hi_meas.aemeasurable.mono_ac
            (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf, ENNReal.toReal_ofReal hp_pos.le]
      simp only [eNorm_eq_self]
      congr 1
      exact lintegral_congr_ae (hg_hi_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    calc eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) ν
        ≤ eLpNorm (iteratedPairDyadicMaximal 𝒟 g_hi) (ENNReal.ofReal p) ν := hM_le
      _ ≤ ENNReal.ofReal (iteratedPairStrongConst d p) *
            dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent d p *
            eLpNorm g_hi (ENNReal.ofReal p) ν :=
          eLpNorm_iteratedPairDyadicMaximal_withDensity_le 𝒟 hp hw hg_hi_meas
      _ = ENNReal.ofReal (iteratedPairStrongConst d p) *
            dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent d p *
            eLpNorm f (ENNReal.ofReal p) ν := by rw [hnorm_f]
  · change eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (iteratedPairStrongConst d p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent d p *
        eLpNorm f (ENNReal.ofReal p) ν
    have hAw_pos : 0 < dyadicStrongMuckenhouptConst 𝒟 p w :=
      zero_lt_one.trans_le (one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1)
    have hCpos : (0 : ℝ≥0∞) < ENNReal.ofReal (iteratedPairStrongConst d p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent d p :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (iteratedPairStrongConst_pos d hp)).ne'
        (ENNReal.rpow_pos hAw_pos hw.2.2.ne).ne'
    rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top hCpos.ne']
    exact le_top

end AllDimsStrong

/-! ### 2. All-Dimension Dyadic Weak-Type Bound (Corollary 2.9) -/

section AllDimsWeak

/-- Prefactor `C_weak(d, p) > 0` for the `d`-dimensional (`2 ≤ d`) dyadic weak-type `(p, p)`
bound (`arXiv:2609.17246v1`, Corollary 2.9). -/
noncomputable def weakDyadicAllDimsConst (d : ℕ) (p : ℝ) : ℝ :=
  weakDyadicTwoDimConst p * iteratedPairStrongConst (d - 2) p ^ p

theorem weakDyadicAllDimsConst_def (d : ℕ) (p : ℝ) :
    weakDyadicAllDimsConst d p =
      weakDyadicTwoDimConst p * iteratedPairStrongConst (d - 2) p ^ p :=
  rfl

/-- Positivity of `weakDyadicAllDimsConst d p` for `1 < p`. -/
theorem weakDyadicAllDimsConst_pos (d : ℕ) {p : ℝ} (hp : 1 < p) :
    0 < weakDyadicAllDimsConst d p := by
  have hw2 := weakDyadicTwoDimConst_pos hp
  have hs := iteratedPairStrongConst_pos (d - 2) hp
  rw [weakDyadicAllDimsConst_def]
  positivity

/-- **Corollary 2.9 (`\label{weak:dyadic:all_dims}`, `arXiv:2609.17246v1`, Section 2),
strict level-set form.** For `2 ≤ d`, `1 < p`, `𝒟 : Fin d → DyadicGrid`,
`w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 p`, `f : (Fin d → ℝ) → F` (`[ENorm F]`), and `t > 0`,
`ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t < dyadicStrongMaximal 𝒟 f x} ≤
ENNReal.ofReal (weakDyadicAllDimsConst d p) *
dyadicStrongMuckenhouptConst 𝒟 p w ^ (weakAllDimsExponent d p * p) *
∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w)`. -/
theorem rpow_mul_withDensity_lt_dyadicStrongMaximal_allDims_le {d : ℕ} (hd : 2 ≤ d)
    (𝒟 : Fin d → DyadicGrid) {p : ℝ} (hp : 1 < p)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {F : Type*} [ENorm F] (f : (Fin d → ℝ) → F) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p *
        (volume.withDensity w) {x | ENNReal.ofReal t < dyadicStrongMaximal 𝒟 f x} ≤
      ENNReal.ofReal (weakDyadicAllDimsConst d p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ (weakAllDimsExponent d p * p) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hAw_ge1 : 1 ≤ dyadicStrongMuckenhouptConst 𝒟 p w :=
    one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1
  have hAw_pos : 0 < dyadicStrongMuckenhouptConst 𝒟 p w := zero_lt_one.trans_le hAw_ge1
  let ν : Measure (Fin d → ℝ) := volume.withDensity w
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ∞ with hftop | hffin
  · have hCpos : (0 : ℝ≥0∞) < ENNReal.ofReal (weakDyadicAllDimsConst d p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ (weakAllDimsExponent d p * p) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (weakDyadicAllDimsConst_pos d hp)).ne'
        (ENNReal.rpow_pos hAw_pos hw.2.2.ne).ne'
    rw [hftop, ENNReal.mul_top hCpos.ne']
    exact le_top
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
  obtain rfl : d = m + 2 := by omega
  obtain ⟨φ, hφ_meas, hφ_le, hφ_rect⟩ := exists_measurable_le_dyadicRect_all 𝒟 (fun y ↦ ‖f y‖ₑ)
  have hM_eq : dyadicStrongMaximal 𝒟 f = dyadicStrongMaximal 𝒟 φ := by
    ext x
    simp only [dyadicStrongMaximal_def, setLAverage_eq, eNorm_eq_self, hφ_rect]
  have hφp_le : ∫⁻ x, φ x ^ p ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂ν :=
    lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hφ_le x) hp_pos.le
  rw [hM_eq]
  refine le_trans ?_ (mul_le_mul_right hφp_le _)
  let h_inner : (Fin (m + 2) → ℝ) → ℝ≥0∞ := fun x ↦
    iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
      (fun y : Fin m → ℝ ↦ φ (Fin.cons (x 0) (Fin.cons (x 1) y)))
      (Fin.tail (Fin.tail x))
  have hh_meas : Measurable h_inner := by
    have hparam_eq : (fun q : (Fin 2 → ℝ) × (Fin m → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin m → ℝ ↦ φ (Fin.cons (q.1 0) (Fin.cons (q.1 1) y))) q.2) =
        fun q ↦ iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin m → ℝ ↦ (φ ∘ (piFinTwoProdEquiv m).symm) (q.1, y)) q.2 := by
      ext q
      simp only [Function.comp_apply, piFinTwoProdEquiv_symm_apply]
    have hparam : Measurable fun q : (Fin 2 → ℝ) × (Fin m → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin m → ℝ ↦ φ (Fin.cons (q.1 0) (Fin.cons (q.1 1) y))) q.2 := by
      rw [hparam_eq]
      exact measurable_iteratedPairDyadicMaximal_param_weak (Fin.tail (Fin.tail 𝒟))
        (hφ_meas.comp (piFinTwoProdEquiv m).symm.measurable)
    have hcomp : h_inner = (fun q : (Fin 2 → ℝ) × (Fin m → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin m → ℝ ↦ φ (Fin.cons (q.1 0) (Fin.cons (q.1 1) y))) q.2) ∘
        piFinTwoProdEquiv m := by
      ext x
      dsimp [h_inner]
      rw [piFinTwoProdEquiv_apply]
      rfl
    rw [hcomp]
    exact hparam.comp (piFinTwoProdEquiv m).measurable
  have hsub_set :
      {x : Fin (m + 2) → ℝ | ENNReal.ofReal t < dyadicStrongMaximal 𝒟 φ x} ⊆
        {x : Fin (m + 2) → ℝ | ENNReal.ofReal t < dyadicCoordPairMaximal 𝒟 0 1 h_inner x} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    calc ENNReal.ofReal t < dyadicStrongMaximal 𝒟 φ x := hx
      _ ≤ iteratedPairDyadicMaximal 𝒟 φ x :=
          dyadicStrongMaximal_le_iteratedPairDyadicMaximal 𝒟 φ x
      _ = dyadicCoordPairMaximal 𝒟 0 1 h_inner x :=
          iteratedPairDyadicMaximal_succ_succ_eq_dyadicCoordPairMaximal 𝒟 φ x
  have houter :
      ENNReal.ofReal t ^ p *
          ν {x | ENNReal.ofReal t < dyadicCoordPairMaximal 𝒟 0 1 h_inner x} ≤
        ENNReal.ofReal (weakDyadicTwoDimConst p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
          ∫⁻ x, h_inner x ^ p ∂ν := by
    refine (rpow_mul_withDensity_lt_dyadicCoordPairMaximal_le_of_slice 𝒟 hw.1 (f := h_inner)
      hh_meas.aemeasurable
      (C := ENNReal.ofReal (weakDyadicTwoDimConst p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1)))) ?_).trans_eq ?_
    · filter_upwards [ae_slice_two_cons 𝒟 hp hw] with y ⟨hy_const, hy_wt⟩
      have h2d := rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le
        (𝒟 := ![𝒟 0, 𝒟 1]) hp hy_wt
        (fun z : Fin 2 → ℝ ↦ h_inner (Fin.cons (z 0) (Fin.cons (z 1) y))) ht
      refine h2d.trans (mul_le_mul_left (mul_le_mul_right ?_ _) _)
      exact ENNReal.rpow_le_rpow hy_const (by positivity)
    · simp only [eNorm_eq_self]
      rfl
  have hinner_lp :
      eLpNorm h_inner (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (iteratedPairStrongConst m p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent m p *
          eLpNorm φ (ENNReal.ofReal p) ν := by
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    have hexp_nonneg : 0 ≤ strongAllDimsExponent m p := by
      rw [strongAllDimsExponent_def]
      have hhalf : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_le_self m 2
      have h1 : ((m / 2 : ℕ) : ℝ) / (2 * p * (p - 1)) ≤ (m : ℝ) / (p - 1) := by
        rw [div_le_div_iff₀ (by positivity) hp1]
        have h2p : 1 ≤ 2 * p := by linarith
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m / 2)) hp1.le,
          mul_nonneg (sub_nonneg.mpr hhalf) hp1.le]
      linarith
    let w₀ : (Fin (m + 2) → ℝ) → ℝ≥0∞ := hw.1.mk w
    have hw₀_m : Measurable w₀ := hw.1.measurable_mk
    have hw₀_ae : w =ᵐ[volume] w₀ := hw.1.ae_eq_mk
    have hconst_w₀ : dyadicStrongMuckenhouptConst 𝒟 p w₀ = dyadicStrongMuckenhouptConst 𝒟 p w := by
      refine le_antisymm ?_ ?_
      · refine dyadicStrongMuckenhouptConst_le_iff.mpr fun k m₀ ↦ ?_
        have h1 : ⨍⁻ x in dyadicRect 𝒟 k m₀, w₀ x ∂volume =
            ⨍⁻ x in dyadicRect 𝒟 k m₀, w x ∂volume := by
          simp only [setLAverage_eq]
          congr 1; exact lintegral_congr_ae (ae_restrict_of_ae hw₀_ae.symm)
        have h2 : ⨍⁻ x in dyadicRect 𝒟 k m₀, w₀ x ^ (-(1 / (p - 1))) ∂volume =
            ⨍⁻ x in dyadicRect 𝒟 k m₀, w x ^ (-(1 / (p - 1))) ∂volume := by
          simp only [setLAverage_eq]
          congr 1
          exact lintegral_congr_ae
            ((ae_restrict_of_ae hw₀_ae.symm).mono fun x hx ↦ by dsimp only; rw [hx])
        rw [h1, h2]
        exact mul_rpow_setLAverage_dyadicRect_le 𝒟 p w k m₀
      · refine dyadicStrongMuckenhouptConst_le_iff.mpr fun k m₀ ↦ ?_
        have h1 : ⨍⁻ x in dyadicRect 𝒟 k m₀, w x ∂volume =
            ⨍⁻ x in dyadicRect 𝒟 k m₀, w₀ x ∂volume := by
          simp only [setLAverage_eq]
          congr 1; exact lintegral_congr_ae (ae_restrict_of_ae hw₀_ae)
        have h2 : ⨍⁻ x in dyadicRect 𝒟 k m₀, w x ^ (-(1 / (p - 1))) ∂volume =
            ⨍⁻ x in dyadicRect 𝒟 k m₀, w₀ x ^ (-(1 / (p - 1))) ∂volume := by
          simp only [setLAverage_eq]
          congr 1
          exact lintegral_congr_ae
            ((ae_restrict_of_ae hw₀_ae).mono fun x hx ↦ by dsimp only; rw [hx])
        rw [h1, h2]
        exact mul_rpow_setLAverage_dyadicRect_le 𝒟 p w₀ k m₀
    have hw₀ : IsDyadicStrongMuckenhouptWeight 𝒟 p w₀ := by
      refine ⟨hw₀_m.aemeasurable, ?_, hconst_w₀ ▸ hw.2.2⟩
      filter_upwards [hw.2.1, hw₀_ae] with x hx heq
      rwa [← heq]
    have hcons_meas : ∀ (z : Fin 2 → ℝ),
        Measurable fun y : Fin m → ℝ ↦
          Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) y) := by
      intro z
      have heq : (fun y : Fin m → ℝ ↦
          Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) y)) =
          fun y : Fin m → ℝ ↦ (piFinTwoProdEquiv m).symm (z, y) := by
        ext y; rw [piFinTwoProdEquiv_symm_apply]
      rw [heq]
      exact (piFinTwoProdEquiv m).symm.measurable.comp (measurable_const.prodMk measurable_id)
    have h_fubini_z : ∀ {g : (Fin (m + 2) → ℝ) → ℝ≥0∞}, Measurable g →
        ∫⁻ x, g x ∂(volume.withDensity w₀) =
          ∫⁻ z : Fin 2 → ℝ,
            ∫⁻ y : Fin m → ℝ, g (Fin.cons (z 0) (Fin.cons (z 1) y))
              ∂(volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) ∂volume := by
      intro g hg
      rw [lintegral_withDensity_eq_lintegral_mul _ hw₀_m hg]
      rw [← (volume_preserving_piFinTwoProdEquiv m).symm.lintegral_comp_emb
        (piFinTwoProdEquiv m).symm.measurableEmbedding]
      rw [Measure.volume_eq_prod,
        lintegral_prod (fun q : (Fin 2 → ℝ) × (Fin m → ℝ) ↦ (w₀ * g) ((piFinTwoProdEquiv m).symm q))
          ((hw₀_m.mul hg).comp (piFinTwoProdEquiv m).symm.measurable).aemeasurable]
      congr 1; ext z
      symm
      refine (lintegral_withDensity_eq_lintegral_mul _ (hw₀_m.comp (hcons_meas z))
        (hg.comp (hcons_meas z))).trans ?_
      congr 1; ext y
      simp only [Pi.mul_apply, Function.comp_apply, piFinTwoProdEquiv_symm_apply]
    let C : ℝ≥0∞ := ENNReal.ofReal (iteratedPairStrongConst m p) *
      dyadicStrongMuckenhouptConst 𝒟 p w₀ ^ strongAllDimsExponent m p
    have hC_meas : Measurable fun z : Fin 2 → ℝ ↦
        ∫⁻ y : Fin m → ℝ, φ (Fin.cons (z 0) (Fin.cons (z 1) y)) ^ p
          ∂(volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) := by
      have hprod_m : Measurable fun q : (Fin 2 → ℝ) × (Fin m → ℝ) ↦
          w₀ ((piFinTwoProdEquiv m).symm q) * φ ((piFinTwoProdEquiv m).symm q) ^ p :=
        (hw₀_m.mul (hφ_meas.pow_const p)).comp (piFinTwoProdEquiv m).symm.measurable
      have heq : (fun z : Fin 2 → ℝ ↦
          ∫⁻ y : Fin m → ℝ, φ (Fin.cons (z 0) (Fin.cons (z 1) y)) ^ p
            ∂(volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y)))) =
          fun z : Fin 2 → ℝ ↦
            ∫⁻ y : Fin m → ℝ,
              w₀ ((piFinTwoProdEquiv m).symm (z, y)) *
                φ ((piFinTwoProdEquiv m).symm (z, y)) ^ p ∂volume := by
        ext z
        refine (lintegral_withDensity_eq_lintegral_mul _ (hw₀_m.comp (hcons_meas z))
          ((hφ_meas.pow_const p).comp (hcons_meas z))).trans ?_
        congr 1; ext y
        simp only [Pi.mul_apply, Function.comp_apply, piFinTwoProdEquiv_symm_apply]
      rw [heq]
      exact hprod_m.lintegral_prod_right'
    have hslice_int : ∀ᵐ z : Fin 2 → ℝ ∂volume,
        ∫⁻ y : Fin m → ℝ, h_inner (Fin.cons (z 0) (Fin.cons (z 1) y)) ^ p
          ∂(volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) ≤
        C ^ p * ∫⁻ y : Fin m → ℝ, φ (Fin.cons (z 0) (Fin.cons (z 1) y)) ^ p
          ∂(volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) := by
      filter_upwards [ae_slice_tail_cons 𝒟 hp hw₀] with z ⟨hz_const, hz_wt⟩
      have hφz_meas : Measurable fun y : Fin m → ℝ ↦ φ (Fin.cons (z 0) (Fin.cons (z 1) y)) :=
        hφ_meas.comp (hcons_meas z)
      have hrec := eLpNorm_iteratedPairDyadicMaximal_withDensity_le
        (Fin.tail (Fin.tail 𝒟)) hp hz_wt hφz_meas
      have hslice_eq : (fun y : Fin m → ℝ ↦ h_inner (Fin.cons (z 0) (Fin.cons (z 1) y))) =
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin m → ℝ ↦ φ (Fin.cons (z 0) (Fin.cons (z 1) y))) := by
        ext y
        dsimp [h_inner]
        simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
      have hle_C :
          eLpNorm (fun y : Fin m → ℝ ↦ h_inner (Fin.cons (z 0) (Fin.cons (z 1) y)))
              (ENNReal.ofReal p)
              (volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) ≤
            C * eLpNorm (fun y : Fin m → ℝ ↦ φ (Fin.cons (z 0) (Fin.cons (z 1) y)))
              (ENNReal.ofReal p)
              (volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) := by
        rw [hslice_eq]
        refine hrec.trans (mul_le_mul_left (mul_le_mul_right ?_ _) _)
        exact ENNReal.rpow_le_rpow hz_const hexp_nonneg
      have hpow := ENNReal.rpow_le_rpow hle_C hp_pos.le
      have hh_y_meas : Measurable fun y : Fin m → ℝ ↦
          h_inner (Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) y)) :=
        hh_meas.comp (hcons_meas z)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
            (hh_y_meas.aemeasurable.mono_ac
              (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
            (hφz_meas.aemeasurable.mono_ac
              (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
      simpa only [eNorm_eq_self] using hpow
    have hint_all :
        ∫⁻ x, h_inner x ^ p ∂(volume.withDensity w₀) ≤
          C ^ p * ∫⁻ x, φ x ^ p ∂(volume.withDensity w₀) := by
      rw [h_fubini_z (hh_meas.pow_const p), h_fubini_z (hφ_meas.pow_const p),
        ← lintegral_const_mul _ hC_meas]
      exact lintegral_mono_ae hslice_int
    have hnorm_w₀ :
        eLpNorm h_inner (ENNReal.ofReal p) (volume.withDensity w₀) ≤
          C * eLpNorm φ (ENNReal.ofReal p) (volume.withDensity w₀) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
            (hh_meas.aemeasurable.mono_ac
              (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
            (hφ_meas.aemeasurable.mono_ac
              (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp_pos.le]
      simp only [eNorm_eq_self]
      refine (ENNReal.rpow_le_rpow hint_all (one_div_nonneg.mpr hp_pos.le)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    have hwd_eq : ν = volume.withDensity w₀ := withDensity_congr_ae hw₀_ae
    rw [hwd_eq]
    simpa only [C, hconst_w₀] using hnorm_w₀
  have hinner_int :
      ∫⁻ x, h_inner x ^ p ∂ν ≤
        ENNReal.ofReal (iteratedPairStrongConst m p ^ p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ (strongAllDimsExponent m p * p) *
          ∫⁻ x, φ x ^ p ∂ν := by
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (hh_meas.aemeasurable.mono_ac
            (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (hφ_meas.aemeasurable.mono_ac
            (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le] at hinner_lp
    simp only [eNorm_eq_self] at hinner_lp
    have hrpow := ENNReal.rpow_le_rpow hinner_lp hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (iteratedPairStrongConst_pos m hp),
      ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow
    simpa only [ν] using hrpow
  have hexp_eq :
      (2 + 1 / (2 * (p - 1))) + strongAllDimsExponent m p * p =
        weakAllDimsExponent (m + 2) p * p := by
    rw [strongAllDimsExponent_def, weakAllDimsExponent_def,
      show (m + 2) / 2 = m / 2 + 1 by omega,
      show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 by push_cast; ring]
    push_cast
    field_simp [hp_pos.ne', hp1.ne']
    ring
  calc ENNReal.ofReal t ^ p * ν {x | ENNReal.ofReal t < dyadicStrongMaximal 𝒟 φ x}
      ≤ ENNReal.ofReal t ^ p *
          ν {x | ENNReal.ofReal t < dyadicCoordPairMaximal 𝒟 0 1 h_inner x} :=
        mul_le_mul_right (measure_mono hsub_set) _
    _ ≤ ENNReal.ofReal (weakDyadicTwoDimConst p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
          ∫⁻ x, h_inner x ^ p ∂ν := houter
    _ ≤ ENNReal.ofReal (weakDyadicTwoDimConst p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
          (ENNReal.ofReal (iteratedPairStrongConst m p ^ p) *
            dyadicStrongMuckenhouptConst 𝒟 p w ^ (strongAllDimsExponent m p * p) *
            ∫⁻ x, φ x ^ p ∂ν) :=
        mul_le_mul_right hinner_int _
    _ = (ENNReal.ofReal (weakDyadicTwoDimConst p) *
            ENNReal.ofReal (iteratedPairStrongConst m p ^ p)) *
          (dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
            dyadicStrongMuckenhouptConst 𝒟 p w ^ (strongAllDimsExponent m p * p)) *
          ∫⁻ x, φ x ^ p ∂ν := by ring
    _ = ENNReal.ofReal (weakDyadicAllDimsConst (m + 2) p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ (weakAllDimsExponent (m + 2) p * p) *
          ∫⁻ x, φ x ^ p ∂ν := by
        rw [weakDyadicAllDimsConst_def, Nat.add_sub_cancel,
          ENNReal.ofReal_mul (weakDyadicTwoDimConst_pos hp).le,
          ← ENNReal.rpow_add _ _ hAw_pos.ne' hw.2.2.ne, hexp_eq]

/-- **Corollary 2.9 (`\label{weak:dyadic:all_dims}`, `arXiv:2609.17246v1`, Section 2),
non-strict level-set form.** -/
theorem rpow_mul_withDensity_le_dyadicStrongMaximal_allDims_le {d : ℕ} (hd : 2 ≤ d)
    (𝒟 : Fin d → DyadicGrid) {p : ℝ} (hp : 1 < p)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {F : Type*} [ENorm F] (f : (Fin d → ℝ) → F) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p *
        (volume.withDensity w) {x | ENNReal.ofReal t ≤ dyadicStrongMaximal 𝒟 f x} ≤
      ENNReal.ofReal (weakDyadicAllDimsConst d p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ (weakAllDimsExponent d p * p) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let ν : Measure (Fin d → ℝ) := volume.withDensity w
  let B := ENNReal.ofReal (weakDyadicAllDimsConst d p) *
    dyadicStrongMuckenhouptConst 𝒟 p w ^ (weakAllDimsExponent d p * p) *
    ∫⁻ x, ‖f x‖ₑ ^ p ∂ν
  rcases eq_or_ne B ∞ with htop | hfin
  · change ENNReal.ofReal t ^ p * ν {x | ENNReal.ofReal t ≤ dyadicStrongMaximal 𝒟 f x} ≤ B
    rw [htop]
    exact le_top
  let s : ℕ → ℝ := fun n ↦ t * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by dsimp [s]; positivity
  have hs_lt : ∀ n : ℕ, s n < t := fun n ↦ by
    dsimp [s]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hs_mono : Monotone s := fun n m hnm ↦ by
    dsimp [s]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm; nlinarith
  have hs_tendsto : Tendsto s atTop (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ ↦ t * (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (t * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero, mul_one] at h1
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [s, Function.comp_def]; push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
  let E : ℕ → Set (Fin d → ℝ) := fun n ↦ {x | ENNReal.ofReal (s n) < dyadicStrongMaximal 𝒟 f x}
  have hE_anti : Antitone E := fun _ _ hnm _ hx ↦
    (ENNReal.ofReal_le_ofReal (hs_mono hnm)).trans_lt hx
  have hE_inter : {x | ENNReal.ofReal t ≤ dyadicStrongMaximal 𝒟 f x} = ⋂ n : ℕ, E n := by
    ext x; simp only [E, mem_ofPred_eq, mem_iInter]
    refine ⟨fun hx n ↦ ((ENNReal.ofReal_lt_ofReal_iff ht).mpr (hs_lt n)).trans_le hx, fun hall ↦ ?_⟩
    exact le_of_tendsto_of_tendsto' ((ENNReal.continuous_ofReal.tendsto t).comp hs_tendsto)
      tendsto_const_nhds fun n ↦ (hall n).le
  have hE0_fin : ν (E 0) ≠ ∞ := fun hinf ↦ hfin <| top_le_iff.mp <|
    (ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hs_pos 0))
      ENNReal.ofReal_ne_top).ne') ▸ hinf ▸
      rpow_mul_withDensity_lt_dyadicStrongMaximal_allDims_le hd 𝒟 hp hw f (hs_pos 0)
  rw [hE_inter]
  exact le_of_tendsto (ENNReal.Tendsto.mul ((ENNReal.continuous_rpow_const.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto t).comp hs_tendsto))
      (.inr (ne_top_of_le_ne_top hE0_fin (measure_mono (iInter_subset E 0))))
      (tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_lt measurable_const
        (measurable_dyadicStrongMaximal 𝒟 f)).nullMeasurableSet) hE_anti ⟨0, hE0_fin⟩)
      (.inr (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)))
    (Eventually.of_forall fun n ↦
      rpow_mul_withDensity_lt_dyadicStrongMaximal_allDims_le hd 𝒟 hp hw f (hs_pos n))

/-- **Corollary 2.9 (`\label{weak:dyadic:all_dims}`, `arXiv:2609.17246v1`, Section 2),
Lorentz `L^{p, ∞}(w)` operator-norm form.** -/
theorem eLorentzNorm_dyadicStrongMaximal_allDims_le {d : ℕ} (hd : 2 ≤ d)
    (𝒟 : Fin d → DyadicGrid) {p : ℝ} (hp : 1 < p)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {F : Type*} [TopologicalSpace F] [ContinuousENorm F] (f : (Fin d → ℝ) → F) :
    eLorentzNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) ∞ (volume.withDensity w) ≤
      ENNReal.ofReal (weakDyadicAllDimsConst d p ^ ((1 : ℝ) / p)) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ weakAllDimsExponent d p *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hAw_pos : 0 < dyadicStrongMuckenhouptConst 𝒟 p w :=
    zero_lt_one.trans_le (one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1)
  let ν : Measure (Fin d → ℝ) := volume.withDensity w
  by_cases hf : AEStronglyMeasurable f ν
  · rw [eLorentzNorm_top_right_eq_iSup_meas_lt (dyadicStrongMaximal 𝒟 f) hp0 hpt ν,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf,
      ENNReal.toReal_ofReal hp_pos.le]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    have hpinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp_pos.le, one_div]
    rw [hpinv]
    simp only [eNorm_eq_self]
    have hlevel := rpow_mul_withDensity_lt_dyadicStrongMaximal_allDims_le hd 𝒟 hp hw f ht
    have hrpow := ENNReal.rpow_le_rpow hlevel (one_div_nonneg.mpr hp_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
      ENNReal.ofReal_rpow_of_pos (weakDyadicAllDimsConst_pos d hp),
      ← ENNReal.rpow_mul, mul_assoc (weakAllDimsExponent d p) p (1 / p),
      mul_one_div_cancel hp_pos.ne', mul_one] at hrpow
    simpa only [ν] using hrpow
  · change eLorentzNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) ∞ ν ≤
      ENNReal.ofReal (weakDyadicAllDimsConst d p ^ ((1 : ℝ) / p)) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ weakAllDimsExponent d p *
        eLpNorm f (ENNReal.ofReal p) ν
    have hCpos : (0 : ℝ≥0∞) < ENNReal.ofReal (weakDyadicAllDimsConst d p ^ ((1 : ℝ) / p)) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ weakAllDimsExponent d p :=
      ENNReal.mul_pos
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (weakDyadicAllDimsConst_pos d hp) _)).ne'
        (ENNReal.rpow_pos hAw_pos hw.2.2.ne).ne'
    rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top hCpos.ne']
    exact le_top

end AllDimsWeak

end Papers.arxiv_2609_17246
