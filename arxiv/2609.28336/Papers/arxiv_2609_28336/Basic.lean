module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2609_28336.RStar

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Realisable Missing-Data Contamination Model and Radon–Nikodym Characterisation

This module defines the missing-not-at-random class `mnar` ($\mathsf{MNAR}_P$) and the
reparametrised realisable contamination model `realisableModel` ($\mathcal{M}(P, \epsilon_1,
\epsilon_2)$) on `RStar`, proves `realisability_characterisation` (Lemma A.1 /
`lemma:realisability-characterisation`), provides density-based construction `measureOfDensity`,
monotonicity/reflection closure lemmas, and defines the canonical Gaussian carrier `normalDist`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-- The class $\mathsf{MNAR}_P$ of all missing-not-at-random versions of a base distribution `P`
on `ℝ`: distributions of `X ⋆ Ω` for arbitrary joint couplings `(X, Ω)` with first marginal `P`. -/
def mnar (P : Measure ℝ) : Set (Measure RStar) :=
  {M : Measure RStar | ∃ γ : Measure (ℝ × Bool), IsProbabilityMeasure γ ∧
    γ.map Prod.fst = P ∧ M = γ.map (fun p ↦ ostar p.1 p.2)}

lemma mnar_def (P : Measure ℝ) :
    mnar P = {M : Measure RStar | ∃ γ : Measure (ℝ × Bool), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = P ∧ M = γ.map (fun p ↦ ostar p.1 p.2)} := rfl

lemma mem_mnar_of_rv {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {P : Measure ℝ} {X : Ω₀ → ℝ} {Ω : Ω₀ → Bool} (hX : Measurable X) (hΩ : Measurable Ω)
    (hlaw : μ₀.map X = P) :
    μ₀.map (fun ω ↦ ostar (X ω) (Ω ω)) ∈ mnar P := by
  refine ⟨μ₀.map (fun ω ↦ (X ω, Ω ω)),
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hΩ).aemeasurable).mpr inferInstance, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst (hX.prodMk hΩ)]
    exact hlaw
  · rw [Measure.map_map measurable_ostar_uncurry (hX.prodMk hΩ)]
    rfl

lemma mnar.isProbabilityMeasure {P : Measure ℝ} {Q : Measure RStar} (hQ : Q ∈ mnar P) :
    IsProbabilityMeasure Q := by
  rcases hQ with ⟨γ, hγ, -, rfl⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_ostar_uncurry.aemeasurable).mpr hγ

lemma self_mem_mnar (P : Measure ℝ) [IsProbabilityMeasure P] :
    P.map RStar.ofReal ∈ mnar P := by
  have h := mem_mnar_of_rv (μ₀ := P) (X := id) (Ω := fun _ ↦ true) measurable_id measurable_const
    Measure.map_id
  simpa using h

lemma dirac_star_mem_mnar (P : Measure ℝ) [IsProbabilityMeasure P] :
    Measure.dirac RStar.star ∈ mnar P := by
  have h := mem_mnar_of_rv (μ₀ := P) (X := id) (Ω := fun _ ↦ false) measurable_id measurable_const
    Measure.map_id
  have hmap : P.map (fun ω ↦ ostar (id ω) false) = Measure.dirac RStar.star := by
    simp only [ostar_false, Measure.map_const, measure_univ, one_smul]
  rwa [hmap] at h

lemma mnar_map_neg {P : Measure ℝ} {Q : Measure RStar} (hQ : Q ∈ mnar P) :
    Q.map RStar.neg ∈ mnar (P.map (-·)) := by
  rcases hQ with ⟨γ, hγ, hfst, rfl⟩
  have hpair : Measurable (fun p : ℝ × Bool ↦ (-p.1, p.2)) :=
    measurable_fst.neg.prodMk measurable_snd
  refine ⟨γ.map (fun p ↦ (-p.1, p.2)),
    (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr hγ, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hpair, ← hfst, Measure.map_map measurable_neg measurable_fst]
    rfl
  · rw [Measure.map_map RStar.measurable_neg measurable_ostar_uncurry,
      Measure.map_map measurable_ostar_uncurry hpair]
    congr 1
    ext ⟨x, b⟩
    cases b <;> simp

/-- Reparametrised realisable contamination model $\mathcal{M}(P, \epsilon_1, \epsilon_2)$:
mixtures $(1 - \epsilon_1 - \epsilon_2) P_\star + \epsilon_1 \delta_{\{\star\}} + \epsilon_2 Q$
with $\epsilon_1, \epsilon_2 \ge 0$, $\epsilon_1 + \epsilon_2 \le 1$, and
$Q \in \mathsf{MNAR}_P$. -/
def realisableModel (P : Measure ℝ) (ε₁ ε₂ : ℝ) : Set (Measure RStar) :=
  {M : Measure RStar | 0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧ ε₁ + ε₂ ≤ 1 ∧ ∃ Q ∈ mnar P,
    M = ENNReal.ofReal (1 - ε₁ - ε₂) • P.map RStar.ofReal +
      ENNReal.ofReal ε₁ • Measure.dirac RStar.star + ENNReal.ofReal ε₂ • Q}

lemma realisableModel_def (P : Measure ℝ) (ε₁ ε₂ : ℝ) :
    realisableModel P ε₁ ε₂ =
      {M : Measure RStar | 0 ≤ ε₁ ∧ 0 ≤ ε₂ ∧ ε₁ + ε₂ ≤ 1 ∧ ∃ Q ∈ mnar P,
        M = ENNReal.ofReal (1 - ε₁ - ε₂) • P.map RStar.ofReal +
          ENNReal.ofReal ε₁ • Measure.dirac RStar.star + ENNReal.ofReal ε₂ • Q} := rfl

lemma realisableModel.isProbabilityMeasure {P : Measure ℝ} [IsProbabilityMeasure P] {ε₁ ε₂ : ℝ}
    {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂) :
    IsProbabilityMeasure M := by
  rcases hM with ⟨h1, h2, h12, Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := mnar.isProbabilityMeasure hQ
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h1, ← ENNReal.ofReal_add (by linarith) h2]
  simp [show 1 - ε₁ - ε₂ + ε₁ + ε₂ = 1 by ring]

private lemma star_eq_of_ofReal_univ_eq {M₁ M₂ : Measure RStar} [IsProbabilityMeasure M₁]
    [IsProbabilityMeasure M₂]
    (huniv : M₁ (RStar.ofReal '' Set.univ) = M₂ (RStar.ofReal '' Set.univ)) :
    M₁ ({RStar.star} : Set RStar) = M₂ ({RStar.star} : Set RStar) := by
  have hcomp : ({RStar.star} : Set RStar)ᶜ = RStar.ofReal '' Set.univ := by
    ext z; cases z <;> simp
  have h1m := measure_add_measure_compl (μ := M₁) RStar.measurableSet_singleton_star
  have h2m := measure_add_measure_compl (μ := M₂) RStar.measurableSet_singleton_star
  rw [measure_univ, hcomp] at h1m h2m
  have hfin : M₂ (RStar.ofReal '' Set.univ) ≠ ⊤ := measure_ne_top M₂ _
  rw [huniv] at h1m
  exact (ENNReal.add_left_inj hfin).mp (h1m.trans h2m.symm)

lemma mem_realisableModel_iff_measure (P : Measure ℝ) [IsProbabilityMeasure P] {ε₁ ε₂ : ℝ}
    (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1) {M : Measure RStar} :
    M ∈ realisableModel P ε₁ ε₂ ↔ IsProbabilityMeasure M ∧ ∀ B : Set ℝ, MeasurableSet B →
      ENNReal.ofReal (1 - ε₁ - ε₂) * P B ≤ M (RStar.ofReal '' B) ∧
        M (RStar.ofReal '' B) ≤ ENNReal.ofReal (1 - ε₁) * P B := by
  constructor
  · intro hM
    refine ⟨realisableModel.isProbabilityMeasure hM, fun B hB ↦ ?_⟩
    rcases hM with ⟨-, -, -, Q, ⟨γ, hγ, hfst, rfl⟩, rfl⟩
    have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hB
    have hpre1 : RStar.ofReal ⁻¹' (RStar.ofReal '' B) = B :=
      Set.preimage_image_eq B RStar.ofReal_injective
    have hstar : RStar.star ∉ RStar.ofReal '' B := by
      rintro ⟨x, -, hx⟩; exact RStar.ofReal_ne_star x hx
    have hQle : γ.map (fun p : ℝ × Bool ↦ ostar p.1 p.2) (RStar.ofReal '' B) ≤ P B := by
      rw [Measure.map_apply measurable_ostar_uncurry hmeas, ← hfst,
        Measure.map_apply measurable_fst hB]
      refine measure_mono fun p hp ↦ ?_
      rcases p with ⟨x, b⟩
      cases b with
      | true =>
        simp only [Set.mem_preimage, ostar_true] at hp ⊢
        rwa [← hpre1]
      | false =>
        simp only [Set.mem_preimage, ostar_false] at hp
        exact (hstar hp).elim
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply RStar.measurable_ofReal hmeas, hpre1, Measure.dirac_apply' _ hmeas,
      Set.indicator_of_notMem hstar, mul_zero, add_zero]
    constructor
    · exact le_add_of_nonneg_right zero_le
    · calc
        ENNReal.ofReal (1 - ε₁ - ε₂) * P B +
            ENNReal.ofReal ε₂ * γ.map (fun p : ℝ × Bool ↦ ostar p.1 p.2) (RStar.ofReal '' B)
          ≤ ENNReal.ofReal (1 - ε₁ - ε₂) * P B + ENNReal.ofReal ε₂ * P B := by gcongr
        _ = (ENNReal.ofReal (1 - ε₁ - ε₂) + ENNReal.ofReal ε₂) * P B := by ring
        _ = ENNReal.ofReal (1 - ε₁) * P B := by
            rw [← ENNReal.ofReal_add (by linarith) h2]
            congr 2; ring
  · rintro ⟨hMprob, hbounds⟩
    refine ⟨h1, h2, h12, ?_⟩
    by_cases hε2 : ε₂ = 0
    · refine ⟨P.map RStar.ofReal, self_mem_mnar P, ?_⟩
      subst hε2
      simp only [sub_zero, ENNReal.ofReal_zero, zero_smul, add_zero]
      let RHS : Measure RStar := ENNReal.ofReal (1 - ε₁) • P.map RStar.ofReal +
        ENNReal.ofReal ε₁ • Measure.dirac RStar.star
      have : IsProbabilityMeasure RHS := ⟨by
        simp only [RHS, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add (by linarith) h1]
        simp [show 1 - ε₁ + ε₁ = 1 by ring]⟩
      have heq_img : ∀ B : Set ℝ, MeasurableSet B →
          M (RStar.ofReal '' B) = RHS (RStar.ofReal '' B) := fun B hB ↦ by
        have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hB
        have hpre : RStar.ofReal ⁻¹' (RStar.ofReal '' B) = B :=
          Set.preimage_image_eq B RStar.ofReal_injective
        have hstar : RStar.star ∉ RStar.ofReal '' B := by
          rintro ⟨x, -, hx⟩; exact RStar.ofReal_ne_star x hx
        have hb := hbounds B hB
        simp only [sub_zero] at hb
        rw [le_antisymm hb.2 hb.1]
        simp [RHS, Measure.map_apply RStar.measurable_ofReal hmeas, hpre,
          Measure.dirac_apply' _ hmeas, hstar]
      exact measure_ext_rStar heq_img
        (star_eq_of_ofReal_univ_eq (heq_img Set.univ MeasurableSet.univ))
    · have hε2pos : 0 < ε₂ := lt_of_le_of_ne h2 (Ne.symm hε2)
      let M_obs : Measure ℝ := M.comap RStar.ofReal
      have hM_obs_apply : ∀ B : Set ℝ, MeasurableSet B → M_obs B = M (RStar.ofReal '' B) :=
        fun B hB ↦ RStar.measurableEmbedding_ofReal.comap_apply M B
      have hM_obs_le : M_obs ≤ ENNReal.ofReal (1 - ε₁) • P := fun B ↦ by
        refine le_trans (measure_mono (subset_toMeasurable P B)) ?_
        rw [hM_obs_apply _ (measurableSet_toMeasurable P B)]
        simpa [measure_toMeasurable] using (hbounds _ (measurableSet_toMeasurable P B)).2
      have hM_obs_ac : M_obs ≪ P := fun B hPB ↦ by
        have hle := hM_obs_le B
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hPB, mul_zero,
          nonpos_iff_eq_zero] at hle
        exact hle
      have : IsFiniteMeasure M_obs := ⟨by
        have h1lt := hM_obs_le Set.univ
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one] at h1lt
        exact h1lt.trans_lt ENNReal.ofReal_lt_top⟩
      let d : ℝ → ℝ≥0∞ := M_obs.rnDeriv P
      have hd_meas : Measurable d := Measure.measurable_rnDeriv M_obs P
      have hd_bounds : ∀ᵐ x ∂P,
          ENNReal.ofReal (1 - ε₁ - ε₂) ≤ d x ∧ d x ≤ ENNReal.ofReal (1 - ε₁) := by
        have hlo : (fun _ : ℝ ↦ ENNReal.ofReal (1 - ε₁ - ε₂)) ≤ᵐ[P] d := by
          refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun B hB _ ↦ ?_
          rw [setLIntegral_const, ← withDensity_apply d hB,
            Measure.withDensity_rnDeriv_eq M_obs P hM_obs_ac, hM_obs_apply B hB]
          exact (hbounds B hB).1
        have hhi : d ≤ᵐ[P] (fun _ : ℝ ↦ ENNReal.ofReal (1 - ε₁)) := by
          refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hd_meas fun B hB _ ↦ ?_
          rw [setLIntegral_const, ← withDensity_apply d hB,
            Measure.withDensity_rnDeriv_eq M_obs P hM_obs_ac, hM_obs_apply B hB]
          exact (hbounds B hB).2
        exact hlo.and hhi
      let g : ℝ → ℝ≥0∞ := fun x ↦ min 1 ((d x - ENNReal.ofReal (1 - ε₁ - ε₂)) / ENNReal.ofReal ε₂)
      have hg_meas : Measurable g :=
        measurable_const.min ((hd_meas.sub measurable_const).div_const _)
      let γ : Measure (ℝ × Bool) :=
        (P.withDensity g).map (fun x ↦ (x, true)) +
          (P.withDensity (fun x ↦ 1 - g x)).map (fun x ↦ (x, false))
      have hγ_fst : γ.map Prod.fst = P := by
        have hm1 : Measurable (fun x : ℝ ↦ (x, true)) := measurable_id.prodMk measurable_const
        have hm2 : Measurable (fun x : ℝ ↦ (x, false)) := measurable_id.prodMk measurable_const
        rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hm1,
          Measure.map_map measurable_fst hm2]
        have hid1 : (Prod.fst ∘ fun x : ℝ ↦ (x, true)) = id := rfl
        have hid2 : (Prod.fst ∘ fun x : ℝ ↦ (x, false)) = id := rfl
        rw [hid1, hid2, Measure.map_id, Measure.map_id]
        refine Measure.ext fun B hB ↦ ?_
        rw [FunLike.coe_add, Pi.add_apply, withDensity_apply _ hB, withDensity_apply _ hB,
          ← lintegral_add_left hg_meas]
        have hsum1 : (fun x ↦ g x + (1 - g x)) = fun _ ↦ (1 : ℝ≥0∞) := by
          ext x; exact add_tsub_cancel_of_le (min_le_left _ _)
        simp [hsum1]
      have hγ_prob : IsProbabilityMeasure γ := ⟨by
        have h1m := Measure.map_apply measurable_fst MeasurableSet.univ (μ := γ)
        rw [Set.preimage_univ, hγ_fst, measure_univ] at h1m
        exact h1m.symm⟩
      let Q : Measure RStar := γ.map (fun p ↦ ostar p.1 p.2)
      refine ⟨Q, ⟨γ, hγ_prob, hγ_fst, rfl⟩, ?_⟩
      have : IsProbabilityMeasure Q := mnar.isProbabilityMeasure ⟨γ, hγ_prob, hγ_fst, rfl⟩
      have hQ_img : ∀ B : Set ℝ, MeasurableSet B →
          Q (RStar.ofReal '' B) = ∫⁻ x in B, g x ∂P := fun B hB ↦ by
        have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hB
        dsimp [Q, γ]
        rw [Measure.map_apply measurable_ostar_uncurry hmeas]
        have hpre : (fun p : ℝ × Bool ↦ ostar p.1 p.2) ⁻¹' (RStar.ofReal '' B) = B ×ˢ {true} := by
          ext ⟨x, b⟩
          cases b with
          | true => simp [RStar.ofReal_injective.eq_iff]
          | false =>
            simp only [Set.mem_preimage, ostar_false, Set.mem_prod, Set.mem_singleton_iff,
              Bool.false_eq_true, and_false, iff_false]
            rintro ⟨y, -, hy⟩; exact RStar.ofReal_ne_star y hy
        have hmt : Measurable (fun x : ℝ ↦ (x, true)) := measurable_id.prodMk measurable_const
        have hmf : Measurable (fun x : ℝ ↦ (x, false)) := measurable_id.prodMk measurable_const
        rw [hpre, FunLike.coe_add, Pi.add_apply,
          Measure.map_apply hmt (hB.prod (.singleton true)),
          Measure.map_apply hmf (hB.prod (.singleton true))]
        have hp1 : (fun x : ℝ ↦ (x, true)) ⁻¹' (B ×ˢ ({true} : Set Bool)) = B := by ext x; simp
        have hp2 : (fun x : ℝ ↦ (x, false)) ⁻¹' (B ×ˢ ({true} : Set Bool)) = ∅ := by ext x; simp
        rw [hp1, hp2, measure_empty, add_zero, withDensity_apply _ hB]
      have hε2_ne0 : ENNReal.ofReal ε₂ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hε2pos
      have hε2_ne_top : ENNReal.ofReal ε₂ ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmul_g : ∀ᵐ x ∂P, ENNReal.ofReal (1 - ε₁ - ε₂) + ENNReal.ofReal ε₂ * g x = d x := by
        refine hd_bounds.mono fun x ⟨hxlo, hxhi⟩ ↦ ?_
        have hsub_le : d x - ENNReal.ofReal (1 - ε₁ - ε₂) ≤ ENNReal.ofReal ε₂ := by
          refine tsub_le_iff_right.mpr (hxhi.trans ?_)
          rw [← ENNReal.ofReal_add h2 (by linarith), show ε₂ + (1 - ε₁ - ε₂) = 1 - ε₁ by ring]
        have hdiv_le1 : (d x - ENNReal.ofReal (1 - ε₁ - ε₂)) / ENNReal.ofReal ε₂ ≤ 1 :=
          (ENNReal.div_le_iff_le_mul (Or.inl hε2_ne0) (Or.inl hε2_ne_top)).mpr
            (by simpa using hsub_le)
        have hg_eq : g x = (d x - ENNReal.ofReal (1 - ε₁ - ε₂)) / ENNReal.ofReal ε₂ :=
          min_eq_right hdiv_le1
        rw [hg_eq, ENNReal.mul_div_cancel hε2_ne0 hε2_ne_top, add_tsub_cancel_of_le hxlo]
      let RHS : Measure RStar := ENNReal.ofReal (1 - ε₁ - ε₂) • P.map RStar.ofReal +
        ENNReal.ofReal ε₁ • Measure.dirac RStar.star + ENNReal.ofReal ε₂ • Q
      have : IsProbabilityMeasure RHS := ⟨by
        simp only [RHS, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add (by linarith) h1, ← ENNReal.ofReal_add (by linarith) h2]
        simp [show 1 - ε₁ - ε₂ + ε₁ + ε₂ = 1 by ring]⟩
      have heq_img : ∀ B : Set ℝ, MeasurableSet B →
          M (RStar.ofReal '' B) = RHS (RStar.ofReal '' B) := fun B hB ↦ by
        have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hB
        have hstar : RStar.star ∉ RStar.ofReal '' B := by
          rintro ⟨x, -, hx⟩; exact RStar.ofReal_ne_star x hx
        have hpre1 : RStar.ofReal ⁻¹' (RStar.ofReal '' B) = B :=
          Set.preimage_image_eq B RStar.ofReal_injective
        simp only [RHS, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Measure.map_apply RStar.measurable_ofReal hmeas, hpre1,
          Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hstar, mul_zero, add_zero,
          hQ_img B hB]
        rw [← lintegral_const_mul _ hg_meas, ← setLIntegral_const,
          ← lintegral_add_left measurable_const]
        have hae : (fun x ↦ ENNReal.ofReal (1 - ε₁ - ε₂) + ENNReal.ofReal ε₂ * g x) =ᵐ[P.restrict B]
            d := ae_restrict_of_ae hmul_g
        rw [lintegral_congr_ae hae, ← withDensity_apply _ hB,
          Measure.withDensity_rnDeriv_eq M_obs P hM_obs_ac, hM_obs_apply B hB]
      exact measure_ext_rStar heq_img
        (star_eq_of_ofReal_univ_eq (heq_img Set.univ MeasurableSet.univ))

/-- Lemma A.1 (`lemma:realisability-characterisation`): when $P \ll \mu$ ($\mu$ $\sigma$-finite),
$M \in \mathcal{M}(P, \epsilon_1, \epsilon_2)$ iff $M$ is a probability measure with
$M \ll \mu_\star$ and $(1 - \epsilon_1 - \epsilon_2) \frac{\mathrm{d}P}{\mathrm{d}\mu}(x) \le
\frac{\mathrm{d}M}{\mathrm{d}\mu_\star}(x) \le
(1 - \epsilon_1) \frac{\mathrm{d}P}{\mathrm{d}\mu}(x)$ for $\mu$-a.e. $x \in \mathbb{R}$. -/
theorem realisability_characterisation {P μ : Measure ℝ} [IsProbabilityMeasure P] [SigmaFinite μ]
    (hP : P ≪ μ) {ε₁ ε₂ : ℝ} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1)
    {M : Measure RStar} :
    M ∈ realisableModel P ε₁ ε₂ ↔ IsProbabilityMeasure M ∧ M ≪ extMeasure μ ∧
      ∀ᵐ x ∂μ, ENNReal.ofReal (1 - ε₁ - ε₂) * P.rnDeriv μ x ≤
          M.rnDeriv (extMeasure μ) (RStar.ofReal x) ∧
        M.rnDeriv (extMeasure μ) (RStar.ofReal x) ≤
          ENNReal.ofReal (1 - ε₁) * P.rnDeriv μ x := by
  have hext_img : ∀ (f : RStar → ℝ≥0∞) {B : Set ℝ}, Measurable f → MeasurableSet B →
      (extMeasure μ).withDensity f (RStar.ofReal '' B) = ∫⁻ x in B, f (RStar.ofReal x) ∂μ := by
    intro f B hf hB
    have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hB
    rw [withDensity_apply _ hmeas, extMeasure_def]
    simp only [Measure.restrict_add]
    have hdirac : (Measure.dirac RStar.star).restrict (RStar.ofReal '' B) = 0 := by
      rw [Measure.restrict_eq_zero]
      have hnot : RStar.star ∉ RStar.ofReal '' B := by
        rintro ⟨x, -, hx⟩; exact RStar.ofReal_ne_star x hx
      simp [hnot]
    rw [hdirac, add_zero]
    have hres : (μ.map RStar.ofReal).restrict (RStar.ofReal '' B) =
        (μ.restrict B).map RStar.ofReal := by
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.restrict_apply hS, Measure.map_apply RStar.measurable_ofReal
        (hS.inter hmeas), Measure.map_apply RStar.measurable_ofReal hS,
        Measure.restrict_apply (RStar.measurable_ofReal hS)]
      congr 1
      ext x; simp [RStar.ofReal_injective.eq_iff]
    rw [hres, lintegral_map hf RStar.measurable_ofReal]
  constructor
  · intro hM
    rcases (mem_realisableModel_iff_measure P h1 h2 h12).mp hM with ⟨hprob, hbounds⟩
    have hMac : M ≪ extMeasure μ := fun S hS ↦ by
      have hzero : ∀ T, MeasurableSet T → extMeasure μ T = 0 → M T = 0 := fun T hT hT0 ↦ by
        rw [extMeasure_apply μ hT, add_eq_zero] at hT0
        have hP0 : P (RStar.ofReal ⁻¹' T) = 0 := hP hT0.1
        have hstar : RStar.star ∉ T := fun hmem ↦ by
          have h1e := hT0.2
          simp [hmem] at h1e
        have hTeq : T = RStar.ofReal '' (RStar.ofReal ⁻¹' T) := by
          ext z; cases z with
          | ofReal x => simp [RStar.ofReal_injective.eq_iff]
          | star => simp [hstar]
        rw [hTeq]
        have hb := (hbounds _ (RStar.measurable_ofReal hT)).2
        rw [hP0, mul_zero, nonpos_iff_eq_zero] at hb
        exact hb
      exact le_antisymm ((measure_mono (subset_toMeasurable (extMeasure μ) S)).trans
        (le_of_eq (hzero _ (measurableSet_toMeasurable _ _)
          (by rw [measure_toMeasurable, hS])))) zero_le
    have hP_eq : ∀ B : Set ℝ, MeasurableSet B →
        P B = ∫⁻ x in B, P.rnDeriv μ x ∂μ := fun B hB ↦ by
      rw [← withDensity_apply _ hB, Measure.withDensity_rnDeriv_eq P μ hP]
    have hM_eq : ∀ B : Set ℝ, MeasurableSet B →
        M (RStar.ofReal '' B) = ∫⁻ x in B, M.rnDeriv (extMeasure μ) (RStar.ofReal x) ∂μ :=
      fun B hB ↦ by
        rw [← hext_img _ (Measure.measurable_rnDeriv M (extMeasure μ)) hB,
          Measure.withDensity_rnDeriv_eq M (extMeasure μ) hMac]
    have hlo : (fun x ↦ ENNReal.ofReal (1 - ε₁ - ε₂) * P.rnDeriv μ x) ≤ᵐ[μ]
        (fun x ↦ M.rnDeriv (extMeasure μ) (RStar.ofReal x)) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
        (measurable_const.mul (Measure.measurable_rnDeriv P μ)) fun B hB _ ↦ ?_
      rw [lintegral_const_mul _ (Measure.measurable_rnDeriv P μ), ← hP_eq B hB, ← hM_eq B hB]
      exact (hbounds B hB).1
    have hhi : (fun x ↦ M.rnDeriv (extMeasure μ) (RStar.ofReal x)) ≤ᵐ[μ]
        (fun x ↦ ENNReal.ofReal (1 - ε₁) * P.rnDeriv μ x) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
        ((Measure.measurable_rnDeriv M (extMeasure μ)).comp RStar.measurable_ofReal)
        fun B hB _ ↦ ?_
      rw [← hM_eq B hB, lintegral_const_mul _ (Measure.measurable_rnDeriv P μ), ← hP_eq B hB]
      exact (hbounds B hB).2
    exact ⟨hprob, hMac, hlo.and hhi⟩
  · rintro ⟨hprob, hMac, hderiv⟩
    refine (mem_realisableModel_iff_measure P h1 h2 h12).mpr ⟨hprob, fun B hB ↦ ?_⟩
    have hM_eq : M (RStar.ofReal '' B) =
        ∫⁻ x in B, M.rnDeriv (extMeasure μ) (RStar.ofReal x) ∂μ := by
      rw [← hext_img _ (Measure.measurable_rnDeriv M (extMeasure μ)) hB,
        Measure.withDensity_rnDeriv_eq M (extMeasure μ) hMac]
    have hP_eq : P B = ∫⁻ x in B, P.rnDeriv μ x ∂μ := by
      rw [← withDensity_apply _ hB, Measure.withDensity_rnDeriv_eq P μ hP]
    rw [hM_eq, hP_eq]
    constructor
    · rw [← lintegral_const_mul _ (Measure.measurable_rnDeriv P μ)]
      exact setLIntegral_mono_ae' hB (hderiv.mono fun x hx _ ↦ hx.1)
    · rw [← lintegral_const_mul _ (Measure.measurable_rnDeriv P μ)]
      exact setLIntegral_mono_ae' hB (hderiv.mono fun x hx _ ↦ hx.2)

/-- Construct a probability measure on `RStar` from a nonnegative density `f` with respect to `μ`
on `ℝ` and mass `c` at `star`. -/
def measureOfDensity (μ : Measure ℝ) (f : ℝ → ℝ) (c : ℝ) : Measure RStar :=
  (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).map RStar.ofReal +
    ENNReal.ofReal c • Measure.dirac RStar.star

lemma measureOfDensity_def (μ : Measure ℝ) (f : ℝ → ℝ) (c : ℝ) :
    measureOfDensity μ f c =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).map RStar.ofReal +
        ENNReal.ofReal c • Measure.dirac RStar.star := rfl

lemma mem_realisableModel_of_density {μ P : Measure ℝ} [IsProbabilityMeasure P]
    {p f : ℝ → ℝ} {c ε₁ ε₂ : ℝ} (hp_meas : Measurable p)
    (htot : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) + ENNReal.ofReal c = 1)
    (hp_eq : P = μ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1)
    (hbounds : ∀ x, (1 - ε₁ - ε₂) * p x ≤ f x ∧ f x ≤ (1 - ε₁) * p x) :
    measureOfDensity μ f c ∈ realisableModel P ε₁ ε₂ := by
  refine (mem_realisableModel_iff_measure P h1 h2 h12).mpr ⟨⟨?_⟩, fun B hB ↦ ?_⟩
  · simp only [measureOfDensity, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one,
      Measure.map_apply RStar.measurable_ofReal MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact htot
  · have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hB
    have hpre : RStar.ofReal ⁻¹' (RStar.ofReal '' B) = B :=
      Set.preimage_image_eq B RStar.ofReal_injective
    have hstar : RStar.star ∉ RStar.ofReal '' B := by
      rintro ⟨x, -, hx⟩; exact RStar.ofReal_ne_star x hx
    simp only [measureOfDensity, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.map_apply RStar.measurable_ofReal hmeas, hpre,
      Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hstar, mul_zero, add_zero,
      withDensity_apply _ hB]
    rw [hp_eq, withDensity_apply _ hB]
    have hmp : Measurable (fun x ↦ ENNReal.ofReal (p x)) := hp_meas.ennreal_ofReal
    constructor
    · rw [← lintegral_const_mul (ENNReal.ofReal (1 - ε₁ - ε₂)) hmp]
      refine setLIntegral_mono' hB fun x _ ↦ ?_
      rw [← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (hbounds x).1
    · rw [← lintegral_const_mul (ENNReal.ofReal (1 - ε₁)) hmp]
      refine setLIntegral_mono' hB fun x _ ↦ ?_
      rw [← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (hbounds x).2

lemma realisableModel_mono {P : Measure ℝ} [IsProbabilityMeasure P] {ε₁ ε₂ ε₁' ε₂' : ℝ}
    (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1)
    (h1' : 0 ≤ ε₁') (h2' : 0 ≤ ε₂') (h12' : ε₁' + ε₂' ≤ 1)
    (hle1 : ε₁' ≤ ε₁) (hle12 : ε₁ + ε₂ ≤ ε₁' + ε₂') :
    realisableModel P ε₁ ε₂ ⊆ realisableModel P ε₁' ε₂' := by
  intro M hM
  rcases (mem_realisableModel_iff_measure P h1 h2 h12).mp hM with ⟨hprob, hb⟩
  refine (mem_realisableModel_iff_measure P h1' h2' h12').mpr ⟨hprob, fun B hB ↦ ?_⟩
  have h1le : ENNReal.ofReal (1 - ε₁' - ε₂') ≤ ENNReal.ofReal (1 - ε₁ - ε₂) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have h2le : ENNReal.ofReal (1 - ε₁) ≤ ENNReal.ofReal (1 - ε₁') :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨le_trans (by gcongr) (hb B hB).1, le_trans (hb B hB).2 (by gcongr)⟩

lemma realisableModel_subset_mnar_zero {P : Measure ℝ} [IsProbabilityMeasure P] {ε₁ ε₂ : ℝ}
    (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1) :
    realisableModel P ε₁ ε₂ ⊆ realisableModel P 0 (ε₁ + ε₂) :=
  realisableModel_mono h1 h2 h12 le_rfl (add_nonneg h1 h2) (by linarith) h1 (by linarith)

lemma mcar_subset_realisableModel {P : Measure ℝ} [IsProbabilityMeasure P] {ε₁ ε₂ : ℝ}
    (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1) :
    realisableModel P (ε₁ + ε₂) 0 ⊆ realisableModel P ε₁ ε₂ :=
  realisableModel_mono (add_nonneg h1 h2) le_rfl (by linarith) h1 h2 h12 (by linarith) (by linarith)

lemma realisableModel_map_neg {P : Measure ℝ} {ε₁ ε₂ : ℝ}
    {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂) :
    M.map RStar.neg ∈ realisableModel (P.map (-·)) ε₁ ε₂ := by
  rcases hM with ⟨h1, h2, h12, Q, hQ, rfl⟩
  refine ⟨h1, h2, h12, Q.map RStar.neg, mnar_map_neg hQ, ?_⟩
  rw [Measure.map_add _ _ RStar.measurable_neg, Measure.map_add _ _ RStar.measurable_neg,
    Measure.map_smul, Measure.map_smul, Measure.map_smul,
    Measure.map_map RStar.measurable_neg RStar.measurable_ofReal,
    Measure.map_map RStar.measurable_ofReal measurable_neg,
    Measure.map_dirac' RStar.measurable_neg RStar.star]
  <;> first | rfl | exact RStar.measurable_neg.aemeasurable

/-- Canonical normal distribution `N(θ, σ^2)` on `ℝ` for location `θ : ℝ` and scale `σ : ℝ`. -/
def normalDist (θ σ : ℝ) : Measure ℝ :=
  gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩

lemma normalDist_def (θ σ : ℝ) :
    normalDist θ σ = gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩ := rfl

lemma normalDist_map_neg (θ σ : ℝ) : (normalDist θ σ).map (-·) = normalDist (-θ) σ :=
  gaussianReal_map_neg

end Papers.arxiv_2609_28336
