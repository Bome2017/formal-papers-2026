module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae-Hwan Choi, Ildoo Kim, "Well-Posedness
   for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in
   Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces", arXiv:2608.19717 (v1),
   https://arxiv.org/abs/2608.19717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19717.Assumptions

import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# A Priori Estimates for Duhamel Candidates in `arXiv:2608.19717v1`

Formalizes Section 5 of `arXiv:2608.19717v1` (`main.tex` lines 1177–1356): structural properties
of `duhamelFourier` and `duhamelCandidate` (`\eqref{u defn}`), unweighted bounds (`Lemma \ref{l2
bounded lemma 1}`), quasi-decreasing weighted bounds (`Corollary \ref{l2 bounded corollary 1}`),
and maximal `φ`-regularity (`Lemma \ref{l2 bounded lemma}`, `\eqref{maximal regularity estimate}`).

## Main declarations

* `Papers.«arxiv-2608.19717».aestronglyMeasurable_duhamelFourier`,
  `Papers.«arxiv-2608.19717».ae_memLp_two_duhamelFourier`,
  `Papers.«arxiv-2608.19717».eLpNorm_duhamelCandidate_eq_duhamelFourier`,
  `Papers.«arxiv-2608.19717».sliceBochnerFourier_duhamelCandidate_ae_eq`,
  `Papers.«arxiv-2608.19717».duhamelCandidate_sub_ae_eq`: structural measurability,
  Plancherel, and linearity properties of the Duhamel candidate.
* `Papers.«arxiv-2608.19717».l2BoundedLemma1`: unweighted a priori estimates
  (`Lemma \ref{l2 bounded lemma 1}`).
* `Papers.«arxiv-2608.19717».l2BoundedCorollary1`: quasi-decreasing weighted a priori estimates
  (`Corollary \ref{l2 bounded corollary 1}`).
* `Papers.«arxiv-2608.19717».l2BoundedLemma`: maximal `φ`-regularity estimate
  (`Lemma \ref{l2 bounded lemma}`).

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{l2 bounded lemma 1}`, `\label{20260321 01}`, `\label{20260321 01-2}`,
    `\label{20260321 02}`: `l2BoundedLemma1` and its components.
  * `\label{l2 bounded corollary 1}`, `\label{20260321 03-2}`, `\label{20260321 04}`:
    `l2BoundedCorollary1` and its components.
  * `\label{l2 bounded lemma}`, `\label{maximal regularity estimate}`: `l2BoundedLemma`,
    `l2BoundedLemma_pseudoDiffOp`, `l2BoundedLemma_fourier`, `l2BoundedLemma_memPhiPotentialLoc`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_19717

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section DuhamelStructural

private lemma lintegral_enorm_sq_eq_eLpNorm_sq {f : E → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x : E, ‖f x‖ₑ ^ 2 ∂volume = eLpNorm f 2 volume ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
  exact lintegral_congr fun x ↦ by rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]

private lemma ae_swap_prod_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {P : α × β → Prop}
    (h : ∀ᵐ p ∂μ.prod ν, P p) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

private lemma ae_memLp_two_of_mem_one {T : ℝ≥0∞} {f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) :
    ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x : E ↦ f (t, x)) 2 volume :=
  hf_loc.ae_memLp_two_IooENN_of_time_weight two_ne_zero aemeasurable_const
    (.of_forall fun _ ↦ zero_lt_one)

private lemma lt_top_of_sq_lt_top {a : ℝ≥0∞} (h : a ^ 2 < ⊤) : a < ⊤ := by
  by_contra htop; rw [not_lt, top_le_iff] at htop; simp [htop] at h

private lemma rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]

private lemma measure_IooENN_le_sum {T : ℝ≥0∞} (hT : 0 < T) :
    ∃ Tseq : ℕ → ℝ, (∀ k, Tseq k ∈ IooENN T) ∧
      volume.restrict (IooENN T) ≤ Measure.sum fun k : ℕ ↦ volume.restrict (Ioo 0 (Tseq k)) := by
  obtain ⟨Tseq, _, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN hT
  exact ⟨Tseq, fun k ↦ ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩, by
    rw [hTseq_union]; exact Measure.restrict_iUnion_le⟩

private lemma setLIntegral_Ioo_sq_le_of_sq (t : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioo 0 t, g s ∂volume) ^ 2 ≤
      ENNReal.ofReal t * ∫⁻ s in Ioo 0 t, g s ^ 2 ∂volume := by
  have hrpow := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
    (μ := volume.restrict (Ioo 0 t)) (u := g) one_le_two
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hrpow
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast] using hrpow

private lemma ae_enorm_cexp_setIntegral_le_one {T : ℝ≥0∞} {ψ : ℝ × E → ℂ}
    (hψ_ell : IsEllipticSymbol T ψ) :
    ∀ᵐ ξ : E ∂volume, ∀ {t : ℝ}, t ∈ IooENN T → ∀ {s : ℝ}, s ∈ Ioo 0 t →
      ‖Complex.exp (∫ r in Ioo s t, ψ (r, ξ))‖ₑ ≤ 1 := by
  rw [isEllipticSymbol_def] at hψ_ell
  filter_upwards [ae_swap_prod_of_ae_prod hψ_ell] with ξ hξ t ht s hs
  rw [← ofReal_norm, Complex.norm_exp, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one, Real.exp_le_one_iff]
  by_cases hint : Integrable (fun r ↦ ψ (r, ξ)) (volume.restrict (Ioo s t))
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    simp only [Complex.reCLM_apply]
    have hsub : Ioo s t ⊆ IooENN T := fun r hr ↦
      ⟨hs.1.trans hr.1, ((ENNReal.ofReal_lt_ofReal_iff ht.1).mpr hr.2).trans ht.2⟩
    exact integral_nonpos_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hξ)
  · rw [integral_undef hint, Complex.zero_re]

private lemma stronglyMeasurable_cexp_setIntegral {T : ℝ≥0∞} {ψ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume)) :
    ∃ E₀ : (ℝ × E) × ℝ → ℂ, StronglyMeasurable E₀ ∧
      ∀ᵐ ξ : E ∂volume, ∀ {t : ℝ}, t ∈ IooENN T → ∀ {s : ℝ}, s ∈ Ioo 0 t →
        E₀ ((t, ξ), s) = Complex.exp (∫ r in Ioo s t, ψ (r, ξ)) := by
  let ψ₀ := hψ_meas.mk ψ
  let g : ((ℝ × E) × ℝ) × ℝ → ℂ :=
    {w | w.1.2 < w.2 ∧ w.2 < w.1.1.1}.indicator fun w ↦ ψ₀ (w.2, w.1.1.2)
  have hg_sm : StronglyMeasurable g := (hψ_meas.stronglyMeasurable_mk.comp_measurable
    (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))).indicator
    ((measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp (measurable_fst.comp measurable_fst))))
  let E₀ : (ℝ × E) × ℝ → ℂ := fun q ↦ Complex.exp (∫ r : ℝ, g (q, r) ∂volume)
  refine ⟨E₀, Complex.continuous_exp.comp_stronglyMeasurable hg_sm.integral_prod_right',
    (ae_swap_prod_of_ae_prod hψ_meas.ae_eq_mk).mono fun ξ hξ t ht s hs ↦ ?_⟩
  have hg_eq : (fun r : ℝ ↦ g (((t, ξ), s), r)) = (Ioo s t).indicator fun r ↦ ψ₀ (r, ξ) := by
    ext r; simp only [g, Set.indicator_apply, Set.mem_ofPred_eq, mem_Ioo]
  have hsub : Ioo s t ⊆ IooENN T := fun r hr ↦
    ⟨hs.1.trans hr.1, ((ENNReal.ofReal_lt_ofReal_iff ht.1).mpr hr.2).trans ht.2⟩
  dsimp only [E₀]; rw [hg_eq, integral_indicator measurableSet_Ioo]
  exact congrArg Complex.exp (integral_congr_ae (Filter.Eventually.mono
    (ae_mono (Measure.restrict_mono hsub le_rfl) hξ) fun _ h ↦ h.symm))

/-- Joint `(μT ⊗ volume)`-a.e. strong measurability of `duhamelFourier T ψ f`. -/
theorem aestronglyMeasurable_duhamelFourier {T : ℝ≥0∞} {ψ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (f : ℝ × E → ℂ) :
    AEStronglyMeasurable (duhamelFourier T ψ f) ((volume.restrict (IooENN T)).prod volume) := by
  let μT := volume.restrict (IooENN T)
  have hF_meas := aestronglyMeasurable_sliceBochnerFourier μT f
  obtain ⟨E₀, hE₀_sm, hE₀_ae⟩ := stronglyMeasurable_cexp_setIntegral hψ_meas
  let F₀ := hF_meas.mk (sliceBochnerFourier μT f)
  let K : (ℝ × E) × ℝ → ℂ :=
    {q | 0 < q.2 ∧ q.2 < q.1.1}.indicator fun q ↦ E₀ q * F₀ (q.2, q.1.2)
  have hK_sm : StronglyMeasurable K :=
    (hE₀_sm.mul (hF_meas.stronglyMeasurable_mk.comp_measurable
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)))
  let D₀ : ℝ × E → ℂ := fun p ↦ ∫ s : ℝ, K (p, s) ∂volume
  refine (hK_sm.integral_prod_right' : StronglyMeasurable D₀).aestronglyMeasurable.congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μT) (ν := (volume : Measure E))).ae
      (ae_restrict_mem (measurableSet_IooENN T)),
    (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := (volume : Measure E))).ae hE₀_ae,
    (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := (volume : Measure E))).ae
      (ae_swap_prod_of_ae_prod hF_meas.ae_eq_mk)] with p hp hE₀_ξ hF_ξ
  have hK_eq : (fun s : ℝ ↦ K (p, s)) = (Ioo 0 p.1).indicator fun s ↦ E₀ (p, s) * F₀ (s, p.2) := by
    ext s; simp only [K, Set.indicator_apply, Set.mem_ofPred_eq, mem_Ioo]
  rw [hK_eq, integral_indicator measurableSet_Ioo]
  refine (integral_congr_ae ?_).trans (duhamelFourier_def T ψ f p).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_mono (Measure.restrict_mono (Ioo_subset_IooENN hp.2.le) le_rfl) hF_ξ] with s hs hFs
  dsimp only [F₀]
  rw [hE₀_ξ hp hs, ← hFs]

private lemma enorm_duhamelFourier_le_on_IooENN {T : ℝ≥0∞} {ψ : ℝ × E → ℂ}
    (hψ_ell : IsEllipticSymbol T ψ) (f : ℝ × E → ℂ) :
    ∀ᵐ ξ : E ∂volume, ∀ t ∈ IooENN T,
      ‖duhamelFourier T ψ f (t, ξ)‖ₑ ≤
        ∫⁻ s in Ioo 0 t, ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume := by
  filter_upwards [ae_enorm_cexp_setIntegral_le_one hψ_ell] with ξ hξ t ht
  rw [duhamelFourier_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_))
  rw [eNorm_mul]; exact mul_le_of_le_one_left bot_le (hξ ht hs)

/-- Pointwise-in-`t` frequency-side bound on `duhamelFourier T ψ f` for `t ∈ (0, T')`. -/
theorem enorm_duhamelFourier_le {T : ℝ≥0∞} {ψ : ℝ × E → ℂ} (hψ_ell : IsEllipticSymbol T ψ)
    (f : ℝ × E → ℂ) {T' : ℝ} (hT' : T' ∈ IooENN T) :
    ∀ᵐ ξ : E ∂volume, ∀ t ∈ Ioo 0 T',
      ‖duhamelFourier T ψ f (t, ξ)‖ₑ ≤
        ∫⁻ s in Ioo 0 t, ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume :=
  (enorm_duhamelFourier_le_on_IooENN hψ_ell f).mono fun _ hξ _ ht ↦
    hξ _ (Ioo_subset_IooENN hT'.2.le ht)

private lemma lintegral_enorm_sq_sliceBochnerFourier_eq {T : ℝ≥0∞} {f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) :
    ∀ᵐ s ∂volume.restrict (IooENN T),
      ∫⁻ ξ : E, ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ^ 2 ∂volume =
        ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume := by
  let μT := volume.restrict (IooENN T)
  have hf_meas := hf_loc.aestronglyMeasurable_IooENN
  filter_upwards [eLpNorm_sliceBochnerFourier_eq hf_meas (ae_memLp_two_of_mem_one hf_loc),
    (aestronglyMeasurable_sliceBochnerFourier μT f).prodMk_left, hf_meas.prodMk_left] with
    s hpl hFs hfs
  rw [lintegral_enorm_sq_eq_eLpNorm_sq hFs, lintegral_enorm_sq_eq_eLpNorm_sq hfs, hpl]

private lemma lintegral_setLIntegral_sliceBochnerFourier_sq_le {T : ℝ≥0∞} {f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) {t : ℝ} (ht : t ∈ IooENN T) :
    ∫⁻ ξ : E, (∫⁻ s in Ioo 0 t,
      ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume) ^ 2 ∂volume ≤
      ENNReal.ofReal t * ∫⁻ s in Ioo 0 t, ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume := by
  let μT := volume.restrict (IooENN T)
  let F := sliceBochnerFourier μT f
  have hμ_le : volume.restrict (Ioo 0 t) ≤ μT :=
    Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
  have hF_am : AEMeasurable (Function.uncurry fun s (ξ : E) ↦ ‖F (s, ξ)‖ₑ ^ 2)
      ((volume.restrict (Ioo 0 t)).prod volume) :=
    ((aestronglyMeasurable_sliceBochnerFourier μT f).mono_measure
      (Measure.prod_mono hμ_le le_rfl)).eNorm.pow_const 2
  calc ∫⁻ ξ : E, (∫⁻ s in Ioo 0 t, ‖F (s, ξ)‖ₑ ∂volume) ^ 2 ∂volume
      ≤ ∫⁻ ξ : E, ENNReal.ofReal t * ∫⁻ s in Ioo 0 t, ‖F (s, ξ)‖ₑ ^ 2 ∂volume ∂volume :=
        lintegral_mono fun ξ ↦ setLIntegral_Ioo_sq_le_of_sq t fun s ↦ ‖F (s, ξ)‖ₑ
    _ = ENNReal.ofReal t * ∫⁻ s in Ioo 0 t, ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_lintegral_swap hF_am,
          lintegral_congr_ae (ae_mono hμ_le (lintegral_enorm_sq_sliceBochnerFourier_eq hf_loc))]

private lemma lintegral_one_sq_lt_top {T : ℝ≥0∞} {f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) {t : ℝ} (ht : t ∈ IooENN T) :
    ∫⁻ s in Ioo 0 t, ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume < ⊤ := by
  have hsq := weightedMixedELpNorm_two_two_time_weight_sq (μ := volume.restrict (Ioo 0 t))
    (w := fun _ ↦ (1 : ℝ)) aemeasurable_const (hf_loc t ht).1
  simp only [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul] at hsq
  rw [← hsq]; exact ENNReal.pow_lt_top (hf_loc t ht).2

/-- Almost every `t`-slice (`t ∈ (0, T)`) of `duhamelFourier T ψ f` belongs to `L²(E)`. -/
theorem ae_memLp_two_duhamelFourier {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) :
    ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ : E ↦ duhamelFourier T ψ f (t, ξ)) 2 volume := by
  filter_upwards [ae_restrict_mem (measurableSet_IooENN T),
    (aestronglyMeasurable_duhamelFourier hψ_meas f).prodMk_left,
    ae_of_all _ (fun _ ↦ enorm_duhamelFourier_le_on_IooENN hψ_ell f)] with t ht htm hbound
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos zero_lt_two,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
    ← lintegral_enorm_sq_eq_eLpNorm_sq htm]
  exact ((lintegral_mono_ae (hbound.mono fun _ hξ ↦ pow_le_pow_left₀ bot_le (hξ t ht) 2)).trans
    (lintegral_setLIntegral_sliceBochnerFourier_sq_le hf_loc ht)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_one_sq_lt_top hf_loc ht))

/-- Slicewise Plancherel `L²` norm identity between `duhamelCandidate` and `duhamelFourier`. -/
theorem eLpNorm_duhamelCandidate_eq_duhamelFourier {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) :
    ∀ᵐ t ∂volume.restrict (IooENN T),
      eLpNorm (fun x : E ↦ duhamelCandidate T ψ f (t, x)) 2 volume =
        eLpNorm (fun ξ : E ↦ duhamelFourier T ψ f (t, ξ)) 2 volume := by
  have hD_meas := aestronglyMeasurable_duhamelFourier hψ_meas f
  have hD_mem := ae_memLp_two_duhamelFourier hψ_meas hψ_ell hf_loc
  filter_upwards [sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hD_meas hD_mem,
    hD_mem] with t hinv hmem
  rw [duhamelCandidate_def, eLpNorm_congr_ae hinv, ← Lp.eNorm_def]
  have hnorm : ‖(Lp.bochnerPlancherelEquiv E ℂ).symm
      (sliceToLp 2 volume (duhamelFourier T ψ f) t)‖ₑ =
      ‖sliceToLp 2 volume (duhamelFourier T ψ f) t‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]
  rw [hnorm, Lp.eNorm_def, eLpNorm_sliceToLp hmem]

/-- Fourier inversion recovery for `duhamelCandidate`. -/
theorem sliceBochnerFourier_duhamelCandidate_ae_eq {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) :
    sliceBochnerFourier (volume.restrict (IooENN T)) (duhamelCandidate T ψ f)
      =ᵐ[(volume.restrict (IooENN T)).prod volume] duhamelFourier T ψ f := by
  rw [duhamelCandidate_def]
  exact sliceBochnerFourier_sliceBochnerFourierInv
    (aestronglyMeasurable_duhamelFourier hψ_meas f)
    (ae_memLp_two_duhamelFourier hψ_meas hψ_ell hf_loc)

private lemma ae_lintegral_sliceBochnerFourier_sq_lt_top {T : ℝ≥0∞} {f : ℝ × E → ℂ}
    (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) {T' : ℝ} (hT' : T' ∈ IooENN T) :
    ∀ᵐ ξ : E ∂volume, ∫⁻ s in Ioo 0 T',
      ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ^ 2 ∂volume < ⊤ := by
  let μT := volume.restrict (IooENN T)
  have hμ_le : volume.restrict (Ioo 0 T') ≤ μT :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hF_am : AEMeasurable (Function.uncurry fun s (ξ : E) ↦
      ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2) ((volume.restrict (Ioo 0 T')).prod volume) :=
    ((aestronglyMeasurable_sliceBochnerFourier μT f).mono_measure
      (Measure.prod_mono hμ_le le_rfl)).eNorm.pow_const 2
  have hswap : AEMeasurable (Function.uncurry fun ξ s ↦ ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2)
      (volume.prod (volume.restrict (Ioo 0 T'))) :=
    hF_am.comp_quasiMeasurePreserving (Measure.measurePreserving_swap
      (μ := volume) (ν := volume.restrict (Ioo 0 T'))).quasiMeasurePreserving
  have hlt : ∫⁻ ξ : E,
      ∫⁻ s in Ioo 0 T', ‖sliceBochnerFourier μT f (s, ξ)‖ₑ ^ 2 ∂volume ∂volume < ⊤ := by
    rw [← lintegral_lintegral_swap hF_am,
      lintegral_congr_ae (ae_mono hμ_le (lintegral_enorm_sq_sliceBochnerFourier_eq hf_loc))]
    exact lintegral_one_sq_lt_top hf_loc hT'
  exact ae_lt_top' hswap.lintegral_prod_right' hlt.ne

private lemma duhamelFourier_sub_ae_eq {T : ℝ≥0∞} {ψ f₁ f₂ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hf₁_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f₁)
    (hf₂_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f₂) :
    duhamelFourier T ψ (f₁ - f₂)
      =ᵐ[(volume.restrict (IooENN T)).prod volume]
      duhamelFourier T ψ f₁ - duhamelFourier T ψ f₂ := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp [IooENN_zero, Filter.EventuallyEq]
  let μT := volume.restrict (IooENN T)
  obtain ⟨E₀, hE₀_sm, hE₀_ae⟩ := stronglyMeasurable_cexp_setIntegral hψ_meas
  obtain ⟨Tseq, hTseq_mem, hle_sum⟩ := measure_IooENN_le_sum hT
  have hF_sub := sliceBochnerFourier_sub hf₁_loc.aestronglyMeasurable_IooENN
    (ae_memLp_two_of_mem_one hf₁_loc) hf₂_loc.aestronglyMeasurable_IooENN
    (ae_memLp_two_of_mem_one hf₂_loc)
  have hF₁_m := aestronglyMeasurable_sliceBochnerFourier μT f₁
  have hF₂_m := aestronglyMeasurable_sliceBochnerFourier μT f₂
  have hle_prod : μT.prod (volume : Measure E) ≤
      Measure.sum fun k : ℕ ↦ (volume.restrict (Ioo 0 (Tseq k))).prod volume := by
    rw [← Measure.prod_sum_left]; exact Measure.prod_mono hle_sum le_rfl
  refine ae_mono hle_prod (Measure.ae_sum_iff.mpr fun k ↦ ?_)
  let T' := Tseq k; have hT' := hTseq_mem k; let μT' := volume.restrict (Ioo 0 T')
  have hgood_ξ : ∀ᵐ ξ : E ∂volume, ∀ t ∈ Ioo 0 T',
      duhamelFourier T ψ (f₁ - f₂) (t, ξ) =
        duhamelFourier T ψ f₁ (t, ξ) - duhamelFourier T ψ f₂ (t, ξ) := by
    filter_upwards [ae_swap_prod_of_ae_prod hF_sub, hE₀_ae, ae_enorm_cexp_setIntegral_le_one hψ_ell,
      hF₁_m.prod_swap.prodMk_left, hF₂_m.prod_swap.prodMk_left,
      ae_lintegral_sliceBochnerFourier_sq_lt_top hf₁_loc hT',
      ae_lintegral_sliceBochnerFourier_sq_lt_top hf₂_loc hT'] with
      ξ hξ_sub hξ_E₀ hξ_exp hF₁_sm hF₂_sm hF₁_fin hF₂_fin t ht
    have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
    have hμt_le : volume.restrict (Ioo 0 t) ≤ μT :=
      Measure.restrict_mono (hsub_t.trans (Ioo_subset_IooENN hT'.2.le)) le_rfl
    have hψ_sm : AEStronglyMeasurable (fun s : ℝ ↦ Complex.exp (∫ r in Ioo s t, ψ (r, ξ)))
        (volume.restrict (Ioo 0 t)) :=
      (hE₀_sm.comp_measurable
        ((measurable_const.prodMk measurable_const).prodMk
          measurable_id)).aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ hs ↦
          hξ_E₀ (Ioo_subset_IooENN hT'.2.le ht) hs)
    have hint_f : ∀ (G : ℝ × E → ℂ), AEStronglyMeasurable (fun s ↦ G (s, ξ)) μT →
        ∫⁻ s in Ioo 0 T', ‖G (s, ξ)‖ₑ ^ 2 ∂volume < ⊤ →
        IntegrableOn (fun s ↦ Complex.exp (∫ r in Ioo s t, ψ (r, ξ)) * G (s, ξ))
          (Ioo 0 t) volume := fun G hGm hGfin ↦ ⟨hψ_sm.mul (hGm.mono_measure hμt_le), by
      have hL1 := lt_top_of_sq_lt_top
        ((setLIntegral_Ioo_sq_le_of_sq T' fun s ↦ ‖G (s, ξ)‖ₑ).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGfin))
      refine ((lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)).trans
        (lintegral_mono_set hsub_t)).trans_lt hL1
      rw [eNorm_mul]
      exact mul_le_of_le_one_left bot_le (hξ_exp (Ioo_subset_IooENN hT'.2.le ht) hs)⟩
    rw [duhamelFourier_def, duhamelFourier_def, duhamelFourier_def,
      ← integral_sub (hint_f _ hF₁_sm hF₁_fin) (hint_f _ hF₂_sm hF₂_fin)]
    exact integral_congr_ae (Filter.Eventually.mono (ae_mono hμt_le hξ_sub) fun s hs ↦ by
      dsimp only [Pi.sub_apply] at hs ⊢; rw [hs, mul_sub])
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μT') (ν := (volume : Measure E))).ae
      (ae_restrict_mem measurableSet_Ioo),
    (Measure.quasiMeasurePreserving_snd (μ := μT') (ν := (volume : Measure E))).ae hgood_ξ] with
    ⟨_, _⟩ ht hξ
  exact hξ _ ht

/-- Subtraction linearity of `duhamelCandidate` in the forcing `f`. -/
theorem duhamelCandidate_sub_ae_eq {T : ℝ≥0∞} {ψ f₁ f₂ : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ)
    (hf₁_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f₁)
    (hf₂_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f₂) :
    duhamelCandidate T ψ (f₁ - f₂)
      =ᵐ[(volume.restrict (IooENN T)).prod volume]
      duhamelCandidate T ψ f₁ - duhamelCandidate T ψ f₂ := by
  rw [duhamelCandidate_def, duhamelCandidate_def, duhamelCandidate_def]
  exact (sliceBochnerFourierInv_congr_ae
    (duhamelFourier_sub_ae_eq hψ_meas hψ_ell hf₁_loc hf₂_loc)).trans
    (sliceBochnerFourierInv_sub (aestronglyMeasurable_duhamelFourier hψ_meas f₁)
      (ae_memLp_two_duhamelFourier hψ_meas hψ_ell hf₁_loc)
      (aestronglyMeasurable_duhamelFourier hψ_meas f₂)
      (ae_memLp_two_duhamelFourier hψ_meas hψ_ell hf₂_loc))

end DuhamelStructural

section L2BoundedLemma1

private lemma isQuasiDecreasingWeight_one (T : ℝ≥0∞) :
    IsQuasiDecreasingWeight T (fun _ : ℝ ↦ 1) 1 :=
  ⟨one_pos, aemeasurable_const, .of_forall fun _ ↦ one_pos, .of_forall fun _ _ ↦ by norm_num⟩

private lemma memWeightedMixedLpLoc_duhamel {T : ℝ≥0∞} {p : ℝ≥0∞} {W : ℝ × E → ℝ}
    {ψ f : ℝ × E → ℂ} (hbound : ∀ t ∈ IooENN T, weightedMixedELpNorm 2 p (volume.restrict (Ioo 0 t))
      W (duhamelCandidate T ψ f) ^ 2 < ⊤) :
    MemWeightedMixedLpLoc T 2 p W (duhamelCandidate T ψ f) := fun t ht ↦
  ⟨(aestronglyMeasurable_sliceBochnerFourierInv _ _).mono_measure
    (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl) le_rfl),
   lt_top_of_sq_lt_top (hbound t ht)⟩

/-- Slicewise `L²` bound for `duhamelCandidate`: for a.e. `t ∈ (0, T)`,
`‖duhamelCandidate T ψ f (t, ·)‖_{L²}^2 ≤ ∫_E (∫_0^t |ℱ[f(s, ·)](ξ)| ds)^2 dξ`. -/
theorem l2BoundedLemma1_eLpNorm_sq_le {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) :
    ∀ᵐ t ∂volume.restrict (IooENN T),
      eLpNorm (fun x : E ↦ duhamelCandidate T ψ f (t, x)) 2 volume ^ 2 ≤
        ∫⁻ ξ : E, (∫⁻ s in Ioo 0 t,
          ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume) ^ 2 ∂volume := by
  filter_upwards [ae_restrict_mem (measurableSet_IooENN T),
    eLpNorm_duhamelCandidate_eq_duhamelFourier hψ_meas hψ_ell hf_loc,
    (aestronglyMeasurable_duhamelFourier hψ_meas f).prodMk_left,
    ae_of_all _ (fun _ ↦ enorm_duhamelFourier_le_on_IooENN hψ_ell f)] with t ht hpl htm hbound
  rw [hpl, ← lintegral_enorm_sq_eq_eLpNorm_sq htm]
  exact lintegral_mono_ae (hbound.mono fun _ hξ ↦ pow_le_pow_left₀ bot_le (hξ t ht) 2)

private lemma weighted_top_sq_le {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) {t : ℝ} (ht : t ∈ IooENN T) :
    weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1)
        (duhamelCandidate T ψ f) ^ 2 ≤
      ENNReal.ofReal Nw *
        weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1) f ^ 2 := by
  let μT := volume.restrict (IooENN T)
  let μt := volume.restrict (Ioo 0 t)
  have hμ_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
  have hf_loc := memWeightedMixedLpLoc_one_of_weight hw hf_w
  have hu_meas : AEStronglyMeasurable (duhamelCandidate T ψ f) (μt.prod volume) :=
    (aestronglyMeasurable_sliceBochnerFourierInv _ _).mono_measure (Measure.prod_mono hμ_le le_rfl)
  rw [weightedMixedELpNorm_restrict_Icc_eq_Ioo,
    weightedMixedELpNorm_two_top_time_weight_sq (w := fun s : ℝ ↦ w s / s)
      ((hw.aemeasurable.mono_measure hμ_le).div measurable_id.aemeasurable) hu_meas,
    weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le) (hf_w t ht).1]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hμ_le hw.ae_pos, hu_meas.prodMk_left,
    ae_mono hμ_le (l2BoundedLemma1_eLpNorm_sq_le hψ_meas hψ_ell hf_loc),
    ae_mono hμ_le (ae_swap_prod_of_ae_prod hw.ae_le_mul)] with s hs hws_pos hsu hle hws_mul
  have hs_mem : s ∈ IooENN T := Ioo_subset_IooENN ht.2.le hs
  have hμs_le : volume.restrict (Ioo 0 s) ≤ μT :=
    Measure.restrict_mono (Ioo_subset_IooENN hs_mem.2.le) le_rfl
  rw [max_eq_left (div_nonneg hws_pos.le hs.1.le), ENNReal.ofReal_div_of_pos hs.1,
    div_eq_mul_inv, mul_assoc, lintegral_enorm_sq_eq_eLpNorm_sq hsu]
  have h1 : (ENNReal.ofReal s)⁻¹ *
        eLpNorm (fun x : E ↦ duhamelCandidate T ψ f (s, x)) 2 volume ^ 2 ≤
      ∫⁻ r in Ioo 0 s, ∫⁻ x : E, ‖f (r, x)‖ₑ ^ 2 ∂volume ∂volume := by
    have hmul := mul_le_mul_of_nonneg_left
      (hle.trans (lintegral_setLIntegral_sliceBochnerFourier_sq_le hf_loc hs_mem))
      (zero_le (a := (ENNReal.ofReal s)⁻¹))
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hs.1).ne'
      ENNReal.ofReal_ne_top, one_mul] at hmul
  calc ENNReal.ofReal (w s) * ((ENNReal.ofReal s)⁻¹ *
        eLpNorm (fun x : E ↦ duhamelCandidate T ψ f (s, x)) 2 volume ^ 2)
      ≤ ∫⁻ r in Ioo 0 s, ENNReal.ofReal (w s) * ∫⁻ x : E, ‖f (r, x)‖ₑ ^ 2 ∂volume ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left h1 bot_le
    _ ≤ ENNReal.ofReal Nw * ∫⁻ r in Ioo 0 t, ENNReal.ofReal (max (w r) 0) *
          ∫⁻ x : E, ‖f (r, x)‖ₑ ^ 2 ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (lintegral_mono_ae ?_).trans (lintegral_mono_set (Ioo_subset_Ioo_right hs.2.le))
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hμs_le hw.ae_pos,
          ae_mono hμs_le hws_mul] with r hr hwr hle_w
        rw [max_eq_left hwr.le, ← mul_assoc, ← ENNReal.ofReal_mul hw.pos.le]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hle_w hr.2)) bot_le

private lemma lintegral_inv_sq_mul_setLIntegral_sq_le {t : ℝ} {H : ℝ × E → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2)⁻¹ *
        ∫⁻ ξ : E, (∫⁻ r in Ioo 0 s, H (r, ξ) ∂volume) ^ 2 ∂volume ∂volume ≤
      4 * ∫⁻ s in Ioo 0 t, ∫⁻ ξ : E, H (s, ξ) ^ 2 ∂volume ∂volume := by
  let I : ℝ × E → ℝ≥0∞ := fun p ↦ ∫⁻ r in Ioo 0 p.1, H (r, p.2) ∂volume
  have hI_m : Measurable I := by
    let K : (ℝ × E) × ℝ → ℝ≥0∞ := {q | 0 < q.2 ∧ q.2 < q.1.1}.indicator fun q ↦ H (q.2, q.1.2)
    have hK_m : Measurable K := (hH.comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst))).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)))
    have heq : I = fun p ↦ ∫⁻ r : ℝ, K (p, r) ∂volume := by
      ext ⟨s, ξ⟩; dsimp only [I]; rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun r ↦ by
        simp only [K, Set.indicator_apply, Set.mem_ofPred_eq, mem_Ioo]
    rw [heq]; exact hK_m.lintegral_prod_right'
  have hM_m : Measurable (fun p : ℝ × E ↦ ENNReal.ofReal (p.1 ^ 2)⁻¹ * I p ^ 2) :=
    ((ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).inv)).comp measurable_fst).mul
      (hI_m.pow_const 2)
  have hsw1 : ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2)⁻¹ * ∫⁻ ξ : E, I (s, ξ) ^ 2 ∂volume ∂volume =
      ∫⁻ ξ : E, ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2)⁻¹ * I (s, ξ) ^ 2 ∂volume ∂volume := by
    have hpull : (fun s : ℝ ↦ ENNReal.ofReal (s ^ 2)⁻¹ * ∫⁻ ξ : E, I (s, ξ) ^ 2 ∂volume) =
        fun s : ℝ ↦ ∫⁻ ξ : E, ENNReal.ofReal (s ^ 2)⁻¹ * I (s, ξ) ^ 2 ∂volume := funext fun s ↦
      (lintegral_const_mul _ (hI_m.comp measurable_prodMk_left |>.pow_const 2)).symm
    change ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2)⁻¹ * ∫⁻ ξ : E, I (s, ξ) ^ 2 ∂volume ∂volume = _
    rw [hpull]; exact lintegral_lintegral_swap hM_m.aemeasurable
  calc ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2)⁻¹ *
          ∫⁻ ξ : E, (∫⁻ r in Ioo 0 s, H (r, ξ) ∂volume) ^ 2 ∂volume ∂volume
      = ∫⁻ ξ : E, ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2)⁻¹ * I (s, ξ) ^ 2 ∂volume ∂volume := hsw1
    _ ≤ ∫⁻ ξ : E, 4 * ∫⁻ s in Ioo 0 t, H (s, ξ) ^ 2 ∂volume ∂volume :=
        lintegral_mono fun _ ↦ lintegral_inv_sq_mul_setLIntegral_Ioo_sq_le
          (hH.comp measurable_prodMk_right)
    _ = 4 * ∫⁻ s in Ioo 0 t, ∫⁻ ξ : E, H (s, ξ) ^ 2 ∂volume ∂volume := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_lintegral_swap (((hH.comp measurable_swap).pow_const 2).aemeasurable)]

private lemma weighted_two_sq_le {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) {t : ℝ} (ht : t ∈ IooENN T) :
    weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2)
        (duhamelCandidate T ψ f) ^ 2 ≤
      4 * ENNReal.ofReal Nw *
        weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1) f ^ 2 := by
  let μT := volume.restrict (IooENN T)
  let μt := volume.restrict (Ioo 0 t)
  have hμ_le : μt ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN ht.2.le) le_rfl
  have hf_loc := memWeightedMixedLpLoc_one_of_weight hw hf_w
  have hu_meas : AEStronglyMeasurable (duhamelCandidate T ψ f) (μt.prod volume) :=
    (aestronglyMeasurable_sliceBochnerFourierInv _ _).mono_measure (Measure.prod_mono hμ_le le_rfl)
  rw [weightedMixedELpNorm_two_two_time_weight_sq (w := fun s : ℝ ↦ w s / s ^ 2)
      ((hw.aemeasurable.mono_measure hμ_le).div (measurable_id.pow_const 2).aemeasurable) hu_meas,
    weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le) (hf_w t ht).1]
  let F := sliceBochnerFourier μT f
  have hF_meas := aestronglyMeasurable_sliceBochnerFourier μT f
  let F₀ := hF_meas.mk F
  let w₀ := (hw.aemeasurable.mono_measure hμ_le).mk w
  have hw_eq : w =ᵐ[μt] w₀ := (hw.aemeasurable.mono_measure hμ_le).ae_eq_mk
  let H : ℝ × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max (w₀ p.1) 0) ^ (1 / 2 : ℝ) * ‖F₀ p‖ₑ
  have hH_m : Measurable H := (((ENNReal.measurable_ofReal.comp
    ((hw.aemeasurable.mono_measure hμ_le).measurable_mk.max measurable_const)).pow_const _).comp
    measurable_fst).mul hF_meas.stronglyMeasurable_mk.measurable.eNorm
  have hF_swap : ∀ᵐ ξ : E ∂volume, ∀ᵐ r ∂μt, ‖F (r, ξ)‖ₑ = ‖F₀ (r, ξ)‖ₑ :=
    (ae_swap_prod_of_ae_prod hF_meas.ae_eq_mk).mono fun _ hξ ↦
      Filter.Eventually.mono (ae_mono hμ_le hξ) fun _ hr ↦ congrArg eNorm hr
  have h1 : ∫⁻ s in Ioo 0 t, ENNReal.ofReal (max (w s / s ^ 2) 0) *
        ∫⁻ x : E, ‖duhamelCandidate T ψ f (s, x)‖ₑ ^ 2 ∂volume ∂volume ≤
      ENNReal.ofReal Nw * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2)⁻¹ *
        ∫⁻ ξ : E, (∫⁻ r in Ioo 0 s, H (r, ξ) ∂volume) ^ 2 ∂volume ∂volume := by
    rw [← lintegral_const_mul' (ENNReal.ofReal Nw) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono hμ_le hw.ae_pos, hu_meas.prodMk_left,
      ae_mono hμ_le (l2BoundedLemma1_eLpNorm_sq_le hψ_meas hψ_ell hf_loc),
      ae_mono hμ_le (ae_swap_prod_of_ae_prod hw.ae_le_mul)] with s hs hws_pos hsu hle hws_mul
    have hμs_t : volume.restrict (Ioo 0 s) ≤ μt :=
      Measure.restrict_mono (Ioo_subset_Ioo_right hs.2.le) le_rfl
    rw [max_eq_left (div_nonneg hws_pos.le (sq_nonneg s)), div_eq_mul_inv, mul_comm (w s),
      ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg s)), mul_assoc,
      lintegral_enorm_sq_eq_eLpNorm_sq hsu]
    have hle_inner : ENNReal.ofReal (w s) *
          eLpNorm (fun x : E ↦ duhamelCandidate T ψ f (s, x)) 2 volume ^ 2 ≤
        ENNReal.ofReal Nw * ∫⁻ ξ : E, (∫⁻ r in Ioo 0 s, H (r, ξ) ∂volume) ^ 2 ∂volume := by
      refine (mul_le_mul_of_nonneg_left hle bot_le).trans ?_
      rw [← lintegral_const_mul' (ENNReal.ofReal (w s)) _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' (ENNReal.ofReal Nw) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (hF_swap.mono fun ξ hξ ↦ ?_)
      rw [← rpow_half_sq (ENNReal.ofReal (w s)), ← mul_pow,
        ← rpow_half_sq (ENNReal.ofReal Nw), ← mul_pow]
      refine pow_le_pow_left₀ bot_le ?_ 2
      have hne : ∀ a : ℝ, ENNReal.ofReal a ^ (1 / 2 : ℝ) ≠ ⊤ := fun _ ↦
        ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
      rw [← lintegral_const_mul' _ _ (hne _), ← lintegral_const_mul' _ _ (hne _)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono (hμs_t.trans hμ_le) hw.ae_pos,
        ae_mono (hμs_t.trans hμ_le) hws_mul, ae_mono hμs_t hw_eq, ae_mono hμs_t hξ] with
        r hr hwr hle_w hr_w hr_F
      dsimp only [H]
      rw [← hr_w, max_eq_left hwr.le, hr_F, ← mul_assoc,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_mul hw.pos.le]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hle_w hr.2)) (by positivity)) bot_le
    exact (mul_le_mul_of_nonneg_left hle_inner bot_le).trans_eq (by ring)
  have h2 : ∫⁻ s in Ioo 0 t, ∫⁻ ξ : E, H (s, ξ) ^ 2 ∂volume ∂volume =
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (max (w s) 0) *
        ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume := by
    have hF_ae_sw := ae_mono hμ_le (Measure.ae_ae_of_ae_prod hF_meas.ae_eq_mk)
    rw [lintegral_congr fun s ↦ by
      rw [show (fun ξ : E ↦ H (s, ξ) ^ 2) = fun ξ ↦ ENNReal.ofReal (max (w₀ s) 0) * ‖F₀ (s, ξ)‖ₑ ^ 2
        from funext fun ξ ↦ by dsimp only [H]; rw [mul_pow, rpow_half_sq],
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]]
    refine lintegral_congr_ae ?_
    filter_upwards [hw_eq, hF_ae_sw,
      ae_mono hμ_le (lintegral_enorm_sq_sliceBochnerFourier_eq hf_loc)] with s hsw hsF hpl
    rw [← hsw, ← hpl]
    exact congrArg (ENNReal.ofReal (max (w s) 0) * ·)
      (lintegral_congr_ae (hsF.mono fun _ hξ ↦ congrArg (· ^ 2) (congrArg eNorm hξ.symm)))
  exact h1.trans ((mul_le_mul_of_nonneg_left (lintegral_inv_sq_mul_setLIntegral_sq_le hH_m)
    bot_le).trans_eq (by rw [h2]; ring))

/-- Unweighted `L^{∞,2}([0, t], 1/t)` bound for `duhamelCandidate T ψ f` against the
`L^{2,2}((0, t))` norm of `f`. -/
theorem l2BoundedLemma1_weightedMixedELpNorm_top_sq_le {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f)
    {t : ℝ} (ht : t ∈ IooENN T) :
    weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t)) (fun p : ℝ × E ↦ p.1⁻¹)
        (duhamelCandidate T ψ f) ^ 2 ≤
      ∫⁻ s in Ioo 0 t, ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume := by
  have h := weighted_top_sq_le (isQuasiDecreasingWeight_one T) hf_loc hψ_meas hψ_ell ht
  simpa only [one_div, ENNReal.ofReal_one, one_mul,
    weightedMixedELpNorm_two_two_time_weight_sq aemeasurable_const (hf_loc t ht).1,
    max_eq_left zero_le_one] using h

/-- Unweighted `L^{∞,2}_{loc}(t⁻¹)` membership for `duhamelCandidate`. -/
theorem l2BoundedLemma1_mem_top {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) :
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ p.1⁻¹) (duhamelCandidate T ψ f) :=
  memWeightedMixedLpLoc_duhamel fun t ht ↦ by
    have hlt := (l2BoundedLemma1_weightedMixedELpNorm_top_sq_le hψ_meas hψ_ell hf_loc ht).trans_lt
      (lintegral_one_sq_lt_top hf_loc ht)
    rwa [weightedMixedELpNorm_restrict_Icc_eq_Ioo] at hlt

/-- Unweighted `L^{2,2}((0, t), t⁻²)` Hardy bound for `duhamelCandidate T ψ f` with constant `4`
against the `L^{2,2}((0, t))` norm of `f`. -/
theorem l2BoundedLemma1_weightedMixedELpNorm_two_sq_le {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f)
    {t : ℝ} (ht : t ∈ IooENN T) :
    weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ (p.1 ^ 2)⁻¹)
        (duhamelCandidate T ψ f) ^ 2 ≤
      4 * ∫⁻ s in Ioo 0 t, ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume := by
  have h := weighted_two_sq_le (isQuasiDecreasingWeight_one T) hf_loc hψ_meas hψ_ell ht
  simpa only [one_div, ENNReal.ofReal_one, mul_one,
    weightedMixedELpNorm_two_two_time_weight_sq aemeasurable_const (hf_loc t ht).1,
    max_eq_left zero_le_one, one_mul] using h

/-- Unweighted `L_{2,loc}(t⁻²)` membership for `duhamelCandidate`. -/
theorem l2BoundedLemma1_mem_two {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) :
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ (p.1 ^ 2)⁻¹) (duhamelCandidate T ψ f) :=
  memWeightedMixedLpLoc_duhamel fun t ht ↦
    (l2BoundedLemma1_weightedMixedELpNorm_two_sq_le hψ_meas hψ_ell hf_loc ht).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (lintegral_one_sq_lt_top hf_loc ht))

/-- **Unweighted a priori estimates** for `duhamelCandidate T ψ f` when `ψ` is jointly
measurable, `IsEllipticSymbol T ψ`, and `f ∈ L_{2,loc}((0, T) × E)`: combines the slicewise
`L²` bound, the `L^{∞,2}_{loc}(t⁻¹)` estimate and membership, and the `L^{2,2}_{loc}(t⁻²)`
Hardy estimate and membership. -/
theorem l2BoundedLemma1 {T : ℝ≥0∞} {ψ f : ℝ × E → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) (hf_loc : MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) f) :
    (∀ᵐ t ∂volume.restrict (IooENN T),
      eLpNorm (fun x : E ↦ duhamelCandidate T ψ f (t, x)) 2 volume ^ 2 ≤
        ∫⁻ ξ : E, (∫⁻ s in Ioo 0 t,
          ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume) ^ 2 ∂volume) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t)) (fun p : ℝ × E ↦ p.1⁻¹)
          (duhamelCandidate T ψ f) ^ 2 ≤
        ∫⁻ s in Ioo 0 t, ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume) ∧
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ p.1⁻¹) (duhamelCandidate T ψ f) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ (p.1 ^ 2)⁻¹)
          (duhamelCandidate T ψ f) ^ 2 ≤
        4 * ∫⁻ s in Ioo 0 t, ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ (p.1 ^ 2)⁻¹) (duhamelCandidate T ψ f) :=
  ⟨l2BoundedLemma1_eLpNorm_sq_le hψ_meas hψ_ell hf_loc,
   fun _ ht ↦ l2BoundedLemma1_weightedMixedELpNorm_top_sq_le hψ_meas hψ_ell hf_loc ht,
   l2BoundedLemma1_mem_top hψ_meas hψ_ell hf_loc,
   fun _ ht ↦ l2BoundedLemma1_weightedMixedELpNorm_two_sq_le hψ_meas hψ_ell hf_loc ht,
   l2BoundedLemma1_mem_two hψ_meas hψ_ell hf_loc⟩

end L2BoundedLemma1

section L2BoundedCorollary1

/-- Slicewise `L²` bound for `duhamelCandidate T ψ f` under `IsQuasiDecreasingWeight T w Nw`
and `f ∈ L_{2,loc}(w)`. -/
theorem l2BoundedCorollary1_eLpNorm_sq_le {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) :
    ∀ᵐ t ∂volume.restrict (IooENN T),
      eLpNorm (fun x : E ↦ duhamelCandidate T ψ f (t, x)) 2 volume ^ 2 ≤
        ∫⁻ ξ : E, (∫⁻ s in Ioo 0 t,
          ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume) ^ 2 ∂volume :=
  l2BoundedLemma1_eLpNorm_sq_le hψ_meas hψ_ell (memWeightedMixedLpLoc_one_of_weight hw hf_w)

/-- Weighted `L^{∞,2}([0, t], w/t)` bound for `duhamelCandidate T ψ f` with constant `Nw`
against the `L^{2,2}((0, t), w)` norm of `f`. -/
theorem l2BoundedCorollary1_weightedMixedELpNorm_top_sq_le {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    {ψ f : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) {t : ℝ} (ht : t ∈ IooENN T) :
    weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1)
        (duhamelCandidate T ψ f) ^ 2 ≤
      ENNReal.ofReal Nw *
        weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1) f ^ 2 :=
  weighted_top_sq_le hw hf_w hψ_meas hψ_ell ht

/-- Weighted `L^{∞,2}_{loc}(w/t)` membership for `duhamelCandidate`. -/
theorem l2BoundedCorollary1_mem_top {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) :
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ w p.1 / p.1) (duhamelCandidate T ψ f) :=
  memWeightedMixedLpLoc_duhamel fun t ht ↦ by
    have hlt := (l2BoundedCorollary1_weightedMixedELpNorm_top_sq_le hw hf_w hψ_meas hψ_ell
      ht).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (hf_w t ht).2))
    rwa [weightedMixedELpNorm_restrict_Icc_eq_Ioo] at hlt

/-- Weighted `L^{2,2}((0, t), w/t²)` Hardy bound for `duhamelCandidate T ψ f` with constant
`4 * Nw` against the `L^{2,2}((0, t), w)` norm of `f`. -/
theorem l2BoundedCorollary1_weightedMixedELpNorm_two_sq_le {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    {ψ f : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) {t : ℝ} (ht : t ∈ IooENN T) :
    weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2)
        (duhamelCandidate T ψ f) ^ 2 ≤
      4 * ENNReal.ofReal Nw *
        weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1) f ^ 2 :=
  weighted_two_sq_le hw hf_w hψ_meas hψ_ell ht

/-- Weighted `L_{2,loc}(w/t²)` membership for `duhamelCandidate`. -/
theorem l2BoundedCorollary1_mem_two {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) :
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2) (duhamelCandidate T ψ f) :=
  memWeightedMixedLpLoc_duhamel fun t ht ↦
    (l2BoundedCorollary1_weightedMixedELpNorm_two_sq_le hw hf_w hψ_meas hψ_ell ht).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
        (ENNReal.pow_lt_top (hf_w t ht).2))

/-- **Weighted a priori estimates** for `duhamelCandidate T ψ f` under
`IsQuasiDecreasingWeight T w Nw` and `f ∈ L_{2,loc}(w)`: combines the slicewise `L²` bound,
the `L^{∞,2}_{loc}(w/t)` estimate and membership, and the `L^{2,2}_{loc}(w/t²)` Hardy estimate
and membership. -/
theorem l2BoundedCorollary1 {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_ell : IsEllipticSymbol T ψ) :
    (∀ᵐ t ∂volume.restrict (IooENN T),
      eLpNorm (fun x : E ↦ duhamelCandidate T ψ f (t, x)) 2 volume ^ 2 ≤
        ∫⁻ ξ : E, (∫⁻ s in Ioo 0 t,
          ‖sliceBochnerFourier (volume.restrict (IooENN T)) f (s, ξ)‖ₑ ∂volume) ^ 2 ∂volume) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1)
          (duhamelCandidate T ψ f) ^ 2 ≤
        ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1) f ^ 2) ∧
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ w p.1 / p.1) (duhamelCandidate T ψ f) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2)
          (duhamelCandidate T ψ f) ^ 2 ≤
        4 * ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1) f ^ 2) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2) (duhamelCandidate T ψ f) :=
  ⟨l2BoundedCorollary1_eLpNorm_sq_le hw hf_w hψ_meas hψ_ell,
   fun _ ht ↦ l2BoundedCorollary1_weightedMixedELpNorm_top_sq_le hw hf_w hψ_meas hψ_ell ht,
   l2BoundedCorollary1_mem_top hw hf_w hψ_meas hψ_ell,
   fun _ ht ↦ l2BoundedCorollary1_weightedMixedELpNorm_two_sq_le hw hf_w hψ_meas hψ_ell ht,
   l2BoundedCorollary1_mem_two hw hf_w hψ_meas hψ_ell⟩

end L2BoundedCorollary1

section L2BoundedLemma

private lemma lintegral_mul_exp_neg_Ioi_le_one {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (a * Real.exp (-a * r)) ∂volume ≤ 1 := by
  have hint : IntegrableOn (fun r : ℝ ↦ a * Real.exp (-a * r)) (Ioi 0) volume :=
    (exp_neg_integrableOn_Ioi 0 ha).const_mul a
  have heq : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (a * Real.exp (-a * r)) ∂volume =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), a * Real.exp (-a * r) ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun r ↦ mul_nonneg ha.le (Real.exp_pos _).le)).symm
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x)) (a * Real.exp (-a * r)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) r := by
      simpa using (hasDerivAt_id r).const_mul (-a)
    convert h1.exp.neg using 1; ring
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-a * x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).neg
  rw [heq, integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp

private lemma lintegral_exp_kernel_mul_sq_le {a : ℝ} (ha : 0 < a) {H : ℝ → ℝ≥0∞} {t : ℝ}
    (hH : AEMeasurable H (volume.restrict (Ioo 0 t))) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal (a * Real.exp (-a * (t - s))) * H s ∂volume) ^ 2 ≤
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (a * Real.exp (-a * (t - s))) * H s ^ 2 ∂volume := by
  let k : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (a * Real.exp (-a * r))
  have hk_m : Measurable k := ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
  have hk_sub : Measurable (fun s : ℝ ↦ k (t - s)) := hk_m.comp (measurable_const.sub measurable_id)
  have hk_int : ∫⁻ s in Ioo 0 t, k (t - s) ∂volume ≤ 1 := by
    have heq : ∫⁻ s in Ioo 0 t, k (t - s) ∂volume = ∫⁻ u in Ioo 0 t, k u ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← (Measure.measurePreserving_sub_left volume t).lintegral_comp
          (hk_m.indicator measurableSet_Ioo)]
      refine lintegral_congr fun u ↦ ?_
      have hmem : t - u ∈ Ioo 0 t ↔ u ∈ Ioo 0 t :=
        ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
         fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
      by_cases hu : u ∈ Ioo 0 t <;> simp [hu, hmem]
    exact heq.trans_le ((lintegral_mono_set Ioo_subset_Ioi_self).trans
      (lintegral_mul_exp_neg_Ioi_le_one ha))
  have hcs := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict (Ioo 0 t))
    hk_sub.aemeasurable (hk_sub.aemeasurable.mul (hH.pow_const 2))
    (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) (by positivity) (by positivity) (by norm_num)
  have hprod : (fun s : ℝ ↦ k (t - s) ^ (1 / 2 : ℝ) * (k (t - s) * H s ^ 2) ^ (1 / 2 : ℝ)) =
      fun s : ℝ ↦ k (t - s) * H s := funext fun s ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ← ENNReal.rpow_mul,
      mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  have hcs1 : ∫⁻ s in Ioo 0 t, k (t - s) * H s ∂volume ≤
      (∫⁻ s in Ioo 0 t, k (t - s) * H s ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, hprod] using hcs.trans (mul_le_of_le_one_left bot_le
      ((ENNReal.rpow_le_rpow hk_int (by positivity)).trans_eq (ENNReal.one_rpow _)))
  exact (pow_le_pow_left₀ bot_le hcs1 2).trans_eq (rpow_half_sq _)

/-- Fourier-side maximal `φ`-regularity estimate: under `IsQuasiDecreasingWeight T w Nw`,
`IsInteriorTimeLocallyIntegrableSymbol T ψ`, and `IsSpectralEllipticSymbol T ψ φ`,
`‖ℱ[duhamelCandidate T ψ f]‖_{L^{2,2}(Ioo 0 T', w |φ|²)}^2 ≤ Nw * ‖f‖_{L^{2,2}(Ioo 0 T', w)}^2`.
-/
theorem l2BoundedLemma_fourier {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ : ℝ × E → ℂ} {φ : E → ℂ}
    {f : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_int : IsInteriorTimeLocallyIntegrableSymbol T ψ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hspec : IsSpectralEllipticSymbol T ψ φ) {T' : ℝ} (hT' : T' ∈ IooENN T) :
    weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2)
        (sliceBochnerFourier (volume.restrict (IooENN T)) (duhamelCandidate T ψ f)) ^ 2 ≤
      ENNReal.ofReal Nw *
        weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1) f ^ 2 := by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hf_loc := memWeightedMixedLpLoc_one_of_weight hw hf_w
  have hD_meas := aestronglyMeasurable_duhamelFourier hψ_meas f
  let F := sliceBochnerFourier μT f
  have hF_meas := aestronglyMeasurable_sliceBochnerFourier μT f
  rw [weightedMixedELpNorm_congr_ae (ae_mono (Measure.prod_mono hμ_le le_rfl)
      (sliceBochnerFourier_duhamelCandidate_ae_eq hψ_meas hspec.isEllipticSymbol hf_loc)),
    weightedMixedELpNorm_two_two_sq (W := fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2)
      ((hw.aemeasurable.mono_measure hμ_le).comp_fst.mul
        ((hφ_meas.norm.aemeasurable.pow_const 2).comp_snd))
      (hD_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)),
    weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le)
      (hf_w T' hT').1]
  have hLHS_am : AEMeasurable (Function.uncurry fun t (ξ : E) ↦
      ENNReal.ofReal (max (w t * ‖φ ξ‖ ^ 2) 0) * ‖duhamelFourier T ψ f (t, ξ)‖ₑ ^ 2)
      (μT'.prod volume) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable (((hw.aemeasurable.mono_measure hμ_le).comp_fst.mul
      ((hφ_meas.norm.aemeasurable.pow_const 2).comp_snd)).max aemeasurable_const)).mul
      ((hD_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).eNorm.pow_const 2)
  have hW_prod : ∀ᵐ p : ℝ × ℝ ∂μT'.prod μT',
      p.2 < p.1 → ENNReal.ofReal (max (w p.1) 0) ≤
        ENNReal.ofReal Nw * ENNReal.ofReal (max (w p.2) 0) := by
    filter_upwards [(Measure.measurePreserving_swap (μ := μT') (ν := μT')).quasiMeasurePreserving.ae
        (ae_mono (Measure.prod_mono hμ_le hμ_le) hw.ae_le_mul),
      (Measure.quasiMeasurePreserving_fst (μ := μT') (ν := μT')).ae (ae_mono hμ_le hw.ae_pos),
      (Measure.quasiMeasurePreserving_snd (μ := μT') (ν := μT')).ae (ae_mono hμ_le hw.ae_pos)]
      with p hp hp1 hp2 hlt
    rw [max_eq_left hp1.le, max_eq_left hp2.le, ← ENNReal.ofReal_mul hw.pos.le]
    exact ENNReal.ofReal_le_ofReal (hp hlt)
  have hξ_bound : ∀ᵐ ξ : E ∂volume,
      ∫⁻ t in Ioo 0 T', ENNReal.ofReal (max (w t * ‖φ ξ‖ ^ 2) 0) *
          ‖duhamelFourier T ψ f (t, ξ)‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal Nw *
          ∫⁻ s in Ioo 0 T', ENNReal.ofReal (max (w s) 0) * ‖F (s, ξ)‖ₑ ^ 2 ∂volume := by
    filter_upwards [hspec.1, hψ_meas.prod_swap.prodMk_left, hψ_int,
      ae_swap_prod_of_ae_prod hspec.2, hF_meas.prod_swap.prodMk_left] with
      ξ hφ_im hψ_sm hψ_int_ξ hψ_re hF_sm
    let a : ℝ := (φ ξ).re
    have hφ_norm : ‖φ ξ‖ = a := by
      have hre : φ ξ = (a : ℂ) := Complex.ext rfl (by simp [hφ_im.1])
      rw [hre, Complex.norm_real, Real.norm_of_nonneg hφ_im.2]
    rcases hφ_im.2.eq_or_lt with ha0 | ha_pos
    · have ha0' : a = 0 := ha0.symm
      simp [hφ_norm, ha0']
    · let k : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (a * Real.exp (-a * r))
      have hk_m : Measurable k := ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      have hpt : ∀ t ∈ Ioo 0 T', (ENNReal.ofReal a * ‖duhamelFourier T ψ f (t, ξ)‖ₑ) ^ 2 ≤
          ∫⁻ s in Ioo 0 t, k (t - s) * ‖F (s, ξ)‖ₑ ^ 2 ∂volume := fun t ht ↦ by
        have hμt_le : volume.restrict (Ioo 0 t) ≤ μT :=
          Measure.restrict_mono ((Ioo_subset_Ioo_right ht.2.le).trans (Ioo_subset_IooENN hT'.2.le))
            le_rfl
        have hkern : ∀ s ∈ Ioo 0 t, ‖Complex.exp (∫ r in Ioo s t, ψ (r, ξ))‖ₑ ≤
            ENNReal.ofReal (Real.exp (-a * (t - s))) := fun s hs ↦ by
          have hsub_st : Ioo s t ⊆ IooENN T :=
            (Ioo_subset_Ioo hs.1.le ht.2.le).trans (Ioo_subset_IooENN hT'.2.le)
          have hint : IntegrableOn (fun r ↦ ψ (r, ξ)) (Ioo s t) volume :=
            ⟨hψ_sm.mono_measure (Measure.restrict_mono hsub_st le_rfl),
             hψ_int_ξ hs.1 hs.2 (((ENNReal.ofReal_lt_ofReal_iff hT'.1).mpr ht.2).trans hT'.2)⟩
          rw [← ofReal_norm, Complex.norm_exp]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
          have : IsFiniteMeasure (volume.restrict (Ioo s t)) :=
            isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
          have hle_int := integral_mono_ae (Complex.reCLM.integrable_comp hint)
            (integrable_const (-a)) (ae_mono (Measure.restrict_mono hsub_st le_rfl) hψ_re)
          simp only [Complex.reCLM_apply, setIntegral_const, Measure.real_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hs.2).le, smul_eq_mul] at hle_int ⊢
          linarith
        have hdu_le : ENNReal.ofReal a * ‖duhamelFourier T ψ f (t, ξ)‖ₑ ≤
            ∫⁻ s in Ioo 0 t, k (t - s) * ‖F (s, ξ)‖ₑ ∂volume := by
          rw [duhamelFourier_def]
          refine (mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) bot_le).trans ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
          dsimp only [F, k]; rw [eNorm_mul, ← mul_assoc, ENNReal.ofReal_mul ha_pos.le]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hkern s hs) bot_le) bot_le
        exact (pow_le_pow_left₀ bot_le hdu_le 2).trans
          (lintegral_exp_kernel_mul_sq_le ha_pos (hF_sm.mono_measure hμt_le).eNorm)
      have hG_bound : ∫⁻ t in Ioo 0 T', ENNReal.ofReal (max (w t * ‖φ ξ‖ ^ 2) 0) *
            ‖duhamelFourier T ψ f (t, ξ)‖ₑ ^ 2 ∂volume ≤
          ∫⁻ t in Ioo 0 T', ENNReal.ofReal (max (w t) 0) *
            ∫⁻ s in Ioo 0 t, k (t - s) * ‖F (s, ξ)‖ₑ ^ 2 ∂volume ∂volume := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
        rw [hφ_norm, show max (w t * a ^ 2) 0 = max (w t) 0 * a ^ 2 by
            rw [max_mul_of_nonneg _ _ (sq_nonneg a), zero_mul],
          ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_pow ha_pos.le, mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (hpt t ht) bot_le
      let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
      let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ k (p.1 - p.2) * ‖F (p.2, ξ)‖ₑ ^ 2
      have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
      have hK_am : AEMeasurable K (μT'.prod μT') :=
        (hk_m.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul
          (((hF_sm.mono_measure hμ_le).eNorm.pow_const 2).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      have hw_am : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (max (w s) 0)) μT' :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          ((hw.aemeasurable.mono_measure hμ_le).max aemeasurable_const)
      let Q₁ : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal (max (w p.1) 0) * K p
      let Q₂ : ℝ × ℝ → ℝ≥0∞ :=
        S.indicator fun p ↦ ENNReal.ofReal Nw * (ENNReal.ofReal (max (w p.2) 0) * K p)
      have hQ₁_am : AEMeasurable Q₁ (μT'.prod μT') :=
        ((hw_am.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          hK_am).indicator hS
      have hQ₂_am : AEMeasurable Q₂ (μT'.prod μT') := (aemeasurable_const.mul
        ((hw_am.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
          hK_am)).indicator hS
      have hrow_eq : ∫⁻ t in Ioo 0 T', ENNReal.ofReal (max (w t) 0) *
            ∫⁻ s in Ioo 0 t, K (t, s) ∂volume ∂volume = ∫⁻ p : ℝ × ℝ, Q₁ p ∂(μT'.prod μT') := by
        rw [lintegral_prod _ hQ₁_am]
        refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
        dsimp only
        rw [← lintegral_const_mul' (ENNReal.ofReal (max (w t) 0)) _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : s ∈ Ioo 0 T'
        · by_cases hst : s < t
          · simp [Q₁, S, hs, hst, show s ∈ Ioo 0 t from ⟨hs.1, hst⟩]
          · simp [Q₁, S, hs, hst, show s ∉ Ioo 0 t from fun h ↦ hst h.2]
        · simp [Q₁, hs, show s ∉ Ioo 0 t from fun h ↦ hs ⟨h.1, h.2.trans ht.2⟩]
      have hQ_ae : Q₁ ≤ᵐ[μT'.prod μT'] Q₂ := hW_prod.mono fun p hp ↦ by
        by_cases hpS : p ∈ S
        · simp only [Q₁, Q₂, Set.indicator_of_mem hpS, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hp hpS) bot_le
        · simp [Q₁, Q₂, hpS]
      have hcol_le : ∫⁻ p : ℝ × ℝ, Q₂ p ∂(μT'.prod μT') ≤
          ENNReal.ofReal Nw *
            ∫⁻ s in Ioo 0 T', ENNReal.ofReal (max (w s) 0) * ‖F (s, ξ)‖ₑ ^ 2 ∂volume := by
        rw [lintegral_prod_symm _ hQ₂_am,
          ← lintegral_const_mul' (ENNReal.ofReal Nw) _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦ ?_)
        let C : ℝ≥0∞ := ENNReal.ofReal Nw * (ENNReal.ofReal (max (w s) 0) * ‖F (s, ξ)‖ₑ ^ 2)
        have h1 : ∫⁻ t in Ioo 0 T', Q₂ (t, s) ∂volume ≤
            ∫⁻ t : ℝ, C * (Ioi (0 : ℝ)).indicator k (t + -s) ∂volume := by
          refine (lintegral_mono fun t ↦ ?_).trans (setLIntegral_le_lintegral _ _)
          by_cases hst : s < t
          · have hpos : 0 < t + -s := by linarith
            simp only [Q₂, S, K, Set.mem_ofPred_eq, hst, Set.indicator_of_mem, mem_Ioi, hpos, C]
            rw [← sub_eq_add_neg]; exact le_of_eq (by ring)
          · simp [Q₂, S, hst]
        refine h1.trans ?_
        have hm : Measurable fun t ↦ (Ioi (0 : ℝ)).indicator k (t + -s) :=
          (hk_m.indicator measurableSet_Ioi).comp
            (measurePreserving_add_right volume (-s)).measurable
        rw [lintegral_const_mul _ hm, (measurePreserving_add_right volume (-s)).lintegral_comp
              (hk_m.indicator measurableSet_Ioi), lintegral_indicator measurableSet_Ioi]
        exact mul_le_of_le_one_right bot_le (lintegral_mul_exp_neg_Ioi_le_one ha_pos)
      exact hG_bound.trans (hrow_eq.trans_le ((lintegral_mono_ae hQ_ae).trans hcol_le))
  have hRHS_am : AEMeasurable (Function.uncurry fun s (ξ : E) ↦
      ENNReal.ofReal (max (w s) 0) * ‖F (s, ξ)‖ₑ ^ 2) (μT'.prod volume) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((hw.aemeasurable.mono_measure hμ_le).comp_fst.max aemeasurable_const)).mul
      ((hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).eNorm.pow_const 2)
  have hRHS_sw : (∫⁻ ξ : E, ∫⁻ s in Ioo 0 T', ENNReal.ofReal (max (w s) 0) *
        ‖F (s, ξ)‖ₑ ^ 2 ∂volume ∂volume) =
      ∫⁻ s in Ioo 0 T', ∫⁻ ξ : E, ENNReal.ofReal (max (w s) 0) *
        ‖F (s, ξ)‖ₑ ^ 2 ∂volume ∂volume := (lintegral_lintegral_swap hRHS_am).symm
  calc ∫⁻ t in Ioo 0 T', ∫⁻ ξ : E, ENNReal.ofReal (max (w t * ‖φ ξ‖ ^ 2) 0) *
        ‖duhamelFourier T ψ f (t, ξ)‖ₑ ^ 2 ∂volume ∂volume
      = ∫⁻ ξ : E, ∫⁻ t in Ioo 0 T', ENNReal.ofReal (max (w t * ‖φ ξ‖ ^ 2) 0) *
          ‖duhamelFourier T ψ f (t, ξ)‖ₑ ^ 2 ∂volume ∂volume :=
        lintegral_lintegral_swap hLHS_am
    _ ≤ ENNReal.ofReal Nw * ∫⁻ ξ : E,
          ∫⁻ s in Ioo 0 T', ENNReal.ofReal (max (w s) 0) * ‖F (s, ξ)‖ₑ ^ 2 ∂volume ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_mono_ae hξ_bound
    _ = ENNReal.ofReal Nw * ∫⁻ s in Ioo 0 T', ENNReal.ofReal (max (w s) 0) *
          ∫⁻ x : E, ‖f (s, x)‖ₑ ^ 2 ∂volume ∂volume := by
        rw [hRHS_sw]
        refine congrArg (ENNReal.ofReal Nw * ·) (lintegral_congr_ae ?_)
        filter_upwards [(hF_meas.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left,
          ae_mono hμ_le (lintegral_enorm_sq_sliceBochnerFourier_eq hf_loc)] with s hsF hpl
        rw [← hpl, lintegral_const_mul'' _ (hsF.eNorm.pow_const 2)]

/-- `MemPhiPotentialLoc T w φ` membership for `duhamelCandidate T ψ f`. -/
theorem l2BoundedLemma_memPhiPotentialLoc {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ : ℝ × E → ℂ}
    {φ : E → ℂ} {f : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_int : IsInteriorTimeLocallyIntegrableSymbol T ψ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hspec : IsSpectralEllipticSymbol T ψ φ) :
    MemPhiPotentialLoc T w φ (duhamelCandidate T ψ f) := by
  have hu_w := memWeightedMixedLpLoc_time_weight_of_div_sq hw.aemeasurable
    (l2BoundedCorollary1_mem_two hw hf_w hψ_meas hspec.isEllipticSymbol)
  refine ⟨hu_w, fun T' hT' ↦ ?_⟩
  have hμ_le : volume.restrict (Ioo 0 T') ≤ volume.restrict (IooENN T) :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  exact ⟨(hu_w T' hT').1, (hu_w T' hT').ae_memLp_two_of_time_weight two_ne_zero
    (hw.aemeasurable.mono_measure hμ_le) (ae_mono hμ_le hw.ae_pos),
    lt_top_of_sq_lt_top ((l2BoundedLemma_fourier hw hf_w hψ_meas hψ_int hφ_meas hspec hT').trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (hf_w T' hT').2)))⟩

private lemma ae_memLp_two_mul_of_memPhiPotentialLoc {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ}
    {φ : E → ℂ} {u : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hφ_meas : AEStronglyMeasurable φ volume) (hu : MemPhiPotentialLoc T w φ u) :
    ∀ᵐ t ∂volume.restrict (IooENN T),
      MemLp (fun ξ : E ↦
        φ ξ * sliceBochnerFourier (volume.restrict (IooENN T)) u (t, ξ)) 2 volume := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp [IooENN_zero]
  let μT := volume.restrict (IooENN T)
  obtain ⟨Tseq, hTseq_mem, hle⟩ := measure_IooENN_le_sum hT
  have hm_prod : AEStronglyMeasurable (fun p : ℝ × E ↦ φ p.2 * sliceBochnerFourier μT u p)
      (μT.prod volume) := hφ_meas.comp_snd.mul (aestronglyMeasurable_sliceBochnerFourier μT u)
  refine ae_mono hle (Measure.ae_sum_iff.mpr fun k ↦ ?_)
  let T' := Tseq k; have hT' := hTseq_mem k
  have hμ_le : volume.restrict (Ioo 0 T') ≤ μT :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hfin := (hu.2 T' hT').2.2
  have hW_meas : AEMeasurable (fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2)
      ((volume.restrict (Ioo 0 T')).prod volume) :=
    (hw.aemeasurable.comp_fst.mul (hφ_meas.norm.comp_snd.aemeasurable.pow_const 2)).mono_measure
      (Measure.prod_mono hμ_le le_rfl)
  rw [weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top hW_meas
    ((aestronglyMeasurable_sliceBochnerFourier μT u).mono_measure
      (Measure.prod_mono hμ_le le_rfl))] at hfin
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top two_ne_zero hfin.ne,
    ae_mono hμ_le hw.ae_pos,
    (hm_prod.mono_measure (Measure.prod_mono hμ_le le_rfl)).prodMk_left] with t ht hwt htm
  rw [memLp_iff, ← eLpNorm_eNorm _ htm]
  have hfn : (fun ξ : E ↦ ENNReal.ofReal (max (w t * ‖φ ξ‖ ^ 2) 0) ^ (1 / (2 : ℝ≥0∞).toReal) *
        ‖sliceBochnerFourier μT u (t, ξ)‖ₑ) =
      fun ξ : E ↦ ENNReal.ofReal (w t) ^ (1 / 2 : ℝ) *
        ‖φ ξ * sliceBochnerFourier μT u (t, ξ)‖ₑ := funext fun ξ ↦ by
    rw [max_eq_left (mul_nonneg hwt.le (sq_nonneg _)), ENNReal.ofReal_mul hwt.le,
      ENNReal.toReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast (ENNReal.ofReal ‖φ ξ‖) 2,
      Nat.cast_ofNat, ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one,
      ofReal_norm, eNorm_mul, mul_assoc]
  rw [hfn, eLpNorm_const_mul_ennreal htm.eNorm.aestronglyMeasurable] at ht
  have hc0 : ENNReal.ofReal (w t) ^ (1 / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hwt) ENNReal.ofReal_ne_top).ne'
  by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hc0] at ht
  exact (lt_irrefl ⊤) ht

/-- Physical-space maximal `φ`-regularity estimate: under a quasi-decreasing weight `w` and
a spectral-elliptic pair `(ψ, φ)`, the weighted `L^2((0, T') × E, w)` norm squared of
`pseudoDiffOp T (fun p ↦ φ p.2) (duhamelCandidate T ψ f)` is bounded by `Nw` times that of
`f`. -/
theorem l2BoundedLemma_pseudoDiffOp {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ : ℝ × E → ℂ}
    {φ : E → ℂ} {f : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_int : IsInteriorTimeLocallyIntegrableSymbol T ψ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hspec : IsSpectralEllipticSymbol T ψ φ) {T' : ℝ} (hT' : T' ∈ IooENN T) :
    weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1)
        (pseudoDiffOp T (fun p : ℝ × E ↦ φ p.2) (duhamelCandidate T ψ f)) ^ 2 ≤
      ENNReal.ofReal Nw *
        weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1) f ^ 2 := by
  let μT := volume.restrict (IooENN T)
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ μT := Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hφu_mem := ae_memLp_two_mul_of_memPhiPotentialLoc hw hφ_meas
    (l2BoundedLemma_memPhiPotentialLoc hw hf_w hψ_meas hψ_int hφ_meas hspec)
  have hop_meas := (aestronglyMeasurable_pseudoDiffOp T (fun p : ℝ × E ↦ φ p.2)
    (duhamelCandidate T ψ f)).mono_measure (Measure.prod_mono hμ_le le_rfl)
  have hprod_meas : AEStronglyMeasurable
      (fun p : ℝ × E ↦ φ p.2 * sliceBochnerFourier μT (duhamelCandidate T ψ f) p)
      (μT'.prod volume) :=
    (hφ_meas.comp_snd.mul (aestronglyMeasurable_sliceBochnerFourier μT _)).mono_measure
      (Measure.prod_mono hμ_le le_rfl)
  have hW_m : AEMeasurable (fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2) (μT'.prod volume) :=
    (hw.aemeasurable.mono_measure hμ_le).comp_fst.mul
      ((hφ_meas.norm.aemeasurable.pow_const 2).comp_snd)
  have heq : weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1)
        (pseudoDiffOp T (fun p : ℝ × E ↦ φ p.2) (duhamelCandidate T ψ f)) ^ 2 =
      weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2)
        (sliceBochnerFourier μT (duhamelCandidate T ψ f)) ^ 2 := by
    rw [weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le) hop_meas,
      weightedMixedELpNorm_two_two_sq hW_m
        ((aestronglyMeasurable_sliceBochnerFourier μT _).mono_measure
          (Measure.prod_mono hμ_le le_rfl))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mono hμ_le hw.ae_pos, hop_meas.prodMk_left, hprod_meas.prodMk_left,
      ae_mono hμ_le (eLpNorm_pseudoDiffOp_two_ae_eq hφ_meas.comp_snd hφu_mem)] with
      t hwt htop htm hpl
    rw [lintegral_enorm_sq_eq_eLpNorm_sq htop, hpl]
    have htm' : AEStronglyMeasurable
        (fun ξ : E ↦ φ ξ * sliceBochnerFourier μT (duhamelCandidate T ψ f) (t, ξ)) volume := htm
    rw [← lintegral_enorm_sq_eq_eLpNorm_sq htm', ← lintegral_const_mul'' _ (htm'.eNorm.pow_const 2)]
    exact lintegral_congr fun ξ ↦ by
      rw [max_eq_left hwt.le, max_eq_left (mul_nonneg hwt.le (sq_nonneg _)),
        ENNReal.ofReal_mul hwt.le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_mul,
        mul_pow, mul_assoc]
  rw [heq]; exact l2BoundedLemma_fourier hw hf_w hψ_meas hψ_int hφ_meas hspec hT'

/-- **Maximal `φ`-regularity estimate**: under a quasi-decreasing weight `w`, an interior
time-locally-integrable symbol `ψ`, and a spectral-elliptic pair `(ψ, φ)`, the Duhamel
candidate belongs to `MemPhiPotentialLoc T w φ` and satisfies the physical- and Fourier-space
weighted `L^2` `φ`-regularity bounds with constant `Nw` on every `(0, T') × E`. -/
theorem l2BoundedLemma {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} {ψ : ℝ × E → ℂ} {φ : E → ℂ}
    {f : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f)
    (hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume))
    (hψ_int : IsInteriorTimeLocallyIntegrableSymbol T ψ)
    (hφ_meas : AEStronglyMeasurable φ volume)
    (hspec : IsSpectralEllipticSymbol T ψ φ) :
    MemPhiPotentialLoc T w φ (duhamelCandidate T ψ f) ∧
    (∀ T' ∈ IooENN T,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1)
          (pseudoDiffOp T (fun p : ℝ × E ↦ φ p.2) (duhamelCandidate T ψ f)) ^ 2 ≤
        ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1) f ^ 2) ∧
    (∀ T' ∈ IooENN T,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1 * ‖φ p.2‖ ^ 2)
          (sliceBochnerFourier (volume.restrict (IooENN T)) (duhamelCandidate T ψ f)) ^ 2 ≤
        ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 T')) (fun p : ℝ × E ↦ w p.1) f ^ 2) :=
  ⟨l2BoundedLemma_memPhiPotentialLoc hw hf_w hψ_meas hψ_int hφ_meas hspec,
   fun _ hT' ↦ l2BoundedLemma_pseudoDiffOp hw hf_w hψ_meas hψ_int hφ_meas hspec hT',
   fun _ hT' ↦ l2BoundedLemma_fourier hw hf_w hψ_meas hψ_int hφ_meas hspec hT'⟩

end L2BoundedLemma

end Papers.arxiv_2608_19717
