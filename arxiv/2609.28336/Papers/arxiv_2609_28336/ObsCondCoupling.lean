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
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.SampleStats

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Conditional Observed Distribution and Sample-Mean Coupling Bridge

This module provides the conditional observed distribution $\mathsf{Law}(Z \mid Z \neq \star)$
under MNAR missingness and the conditional sample-mean coupling bridge used throughout the
nonparametric confidence interval upper bounds in Ma, Verchand, Gao, and Samworth
(`arXiv:2609.28336v1`, Section 3.1.2 and Appendix D):

- `obsCondMeasure`: conditional distribution $\mathsf{Law}(Z \mid Z \neq \star)$ on `ℝ`, together
  with `realisableModel_subset_mnar`, `obsCondMeasure_le_smul`,
  `obsCondMeasure_absolutelyContinuous`, `rnDeriv_obsCondMeasure_le`,
  `integrable_obsCondMeasure_of_integrable`, `memLp_obsCondMeasure_of_memLp`,
  `mnar_restrict_true_map_fst`, and `mnar_split_integral`.
- `pi_prob_xBar_bad_le`: conditioning bridge reducing sample-mean tail probabilities of $\bar{Z}_n$
  under $M^{\otimes n}$ to i.i.d. sample-mean tails under `obsCondMeasure M`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Conditional Observed Distribution `obsCondMeasure` and MNAR Decomposition -/

section ObsCondMeasure

/-- Conditional distribution $\mathsf{Law}(Z \mid Z \neq \star)$ on `ℝ` associated with a measure
`M` on `RStar`. -/
def obsCondMeasure (M : Measure RStar) : Measure ℝ :=
  (ENNReal.ofReal (M.real (RStar.ofReal '' Set.univ)))⁻¹ • M.comap RStar.ofReal

lemma obsCondMeasure_def (M : Measure RStar) :
    obsCondMeasure M =
      (ENNReal.ofReal (M.real (RStar.ofReal '' Set.univ)))⁻¹ • M.comap RStar.ofReal := by
  rfl

lemma obsCondMeasure_apply (M : Measure RStar) (B : Set ℝ) :
    obsCondMeasure M B =
      (ENNReal.ofReal (M.real (RStar.ofReal '' Set.univ)))⁻¹ * M (RStar.ofReal '' B) := by
  rw [obsCondMeasure_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    RStar.measurableEmbedding_ofReal.comap_apply]

lemma isProbabilityMeasure_obsCondMeasure (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    IsProbabilityMeasure (obsCondMeasure M) := ⟨by
  have hp_ne : M (RStar.ofReal '' Set.univ) ≠ 0 := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [obsCondMeasure_apply M Set.univ, ofReal_measureReal]
  exact ENNReal.inv_mul_cancel hp_ne (measure_ne_top M _)⟩

/-- Every distribution in `realisableModel P ε₁ ε₂` belongs to `mnar P`. -/
lemma realisableModel_subset_mnar (P : Measure ℝ) [IsProbabilityMeasure P] (ε₁ ε₂ : ℝ) :
    realisableModel P ε₁ ε₂ ⊆ mnar P := by
  intro M hM
  rw [realisableModel_def] at hM
  rcases hM with ⟨h1, h2, h12, Q, hQ, rfl⟩
  rw [mnar_def] at hQ ⊢
  rcases hQ with ⟨γ, hγ, hfst, rfl⟩
  have hmt : Measurable (fun x : ℝ ↦ (x, true)) := measurable_id.prodMk measurable_const
  have hmf : Measurable (fun x : ℝ ↦ (x, false)) := measurable_id.prodMk measurable_const
  let γ' : Measure (ℝ × Bool) :=
    ENNReal.ofReal (1 - ε₁ - ε₂) • P.map (fun x ↦ (x, true)) +
      ENNReal.ofReal ε₁ • P.map (fun x ↦ (x, false)) +
      ENNReal.ofReal ε₂ • γ
  have hγ'_prob : IsProbabilityMeasure γ' := ⟨by
    have : IsProbabilityMeasure (P.map (fun x : ℝ ↦ (x, true))) :=
      (Measure.isProbabilityMeasure_map_iff hmt.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map (fun x : ℝ ↦ (x, false))) :=
      (Measure.isProbabilityMeasure_map_iff hmf.aemeasurable).mpr inferInstance
    simp only [γ', FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) h1, ← ENNReal.ofReal_add (by linarith) h2]
    simp [show 1 - ε₁ - ε₂ + ε₁ + ε₂ = 1 by ring]⟩
  refine ⟨γ', hγ'_prob, ?_, ?_⟩
  · dsimp [γ']
    rw [Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst hmt, Measure.map_map measurable_fst hmf, hfst]
    have hid1 : (Prod.fst ∘ fun x : ℝ ↦ (x, true)) = id := rfl
    have hid2 : (Prod.fst ∘ fun x : ℝ ↦ (x, false)) = id := rfl
    rw [hid1, hid2, Measure.map_id, ← add_smul, ← add_smul,
      ← ENNReal.ofReal_add (by linarith) h1, ← ENNReal.ofReal_add (by linarith) h2]
    simp [show 1 - ε₁ - ε₂ + ε₁ + ε₂ = 1 by ring]
  · dsimp [γ']
    rw [Measure.map_add _ _ measurable_ostar_uncurry,
      Measure.map_add _ _ measurable_ostar_uncurry,
      Measure.map_smul _ measurable_ostar_uncurry.aemeasurable,
      Measure.map_smul _ measurable_ostar_uncurry.aemeasurable,
      Measure.map_smul _ measurable_ostar_uncurry.aemeasurable,
      Measure.map_map measurable_ostar_uncurry hmt,
      Measure.map_map measurable_ostar_uncurry hmf]
    have hcomp1 : ((fun p : ℝ × Bool ↦ ostar p.1 p.2) ∘ fun x : ℝ ↦ (x, true)) =
        RStar.ofReal := by ext x; simp
    have hcomp2 : ((fun p : ℝ × Bool ↦ ostar p.1 p.2) ∘ fun x : ℝ ↦ (x, false)) =
        fun _ ↦ RStar.star := by ext x; simp
    rw [hcomp1, hcomp2, Measure.map_const, measure_univ, one_smul]

/-- For `M ∈ mnar P` with `p = M(ℝ)`, `obsCondMeasure M ≤ (ENNReal.ofReal p)⁻¹ • P`. -/
lemma obsCondMeasure_le_smul {P : Measure ℝ} {M : Measure RStar} (hM : M ∈ mnar P) :
    obsCondMeasure M ≤ (ENNReal.ofReal (M.real (RStar.ofReal '' Set.univ)))⁻¹ • P := by
  rw [mnar_def] at hM
  rcases hM with ⟨γ, _, hfst, rfl⟩
  intro B
  let T : Set ℝ := toMeasurable P B
  have hT : MeasurableSet T := measurableSet_toMeasurable P B
  have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hT
  have hM_le : γ.map (fun p : ℝ × Bool ↦ ostar p.1 p.2) (RStar.ofReal '' T) ≤ P T := by
    rw [Measure.map_apply measurable_ostar_uncurry hmeas]
    conv_rhs => rw [← hfst]
    rw [Measure.map_apply measurable_fst hT]
    refine measure_mono fun p hp ↦ ?_
    rcases p with ⟨x, b⟩
    cases b with
    | true =>
      simp only [Set.mem_preimage, ostar_true] at hp ⊢
      rcases hp with ⟨y, hy, hyx⟩
      exact RStar.ofReal_injective hyx ▸ hy
    | false =>
      simp only [Set.mem_preimage, ostar_false] at hp
      rcases hp with ⟨y, -, hy⟩
      exact (RStar.ofReal_ne_star y hy).elim
  calc
    obsCondMeasure (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2) B
      ≤ obsCondMeasure (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2) T :=
        measure_mono (subset_toMeasurable P B)
    _ = (ENNReal.ofReal ((γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2).real
          (RStar.ofReal '' Set.univ)))⁻¹ *
          (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2) (RStar.ofReal '' T) :=
        obsCondMeasure_apply _ _
    _ ≤ (ENNReal.ofReal ((γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2).real
          (RStar.ofReal '' Set.univ)))⁻¹ * P T := by gcongr
    _ = ((ENNReal.ofReal ((γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2).real
          (RStar.ofReal '' Set.univ)))⁻¹ • P) B := by
        simp [T, measure_toMeasurable]

lemma obsCondMeasure_absolutelyContinuous {P : Measure ℝ} {M : Measure RStar} (hM : M ∈ mnar P) :
    obsCondMeasure M ≪ P := by
  intro B hPB
  have hle := obsCondMeasure_le_smul hM B
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hPB, mul_zero,
    nonpos_iff_eq_zero] at hle
  exact hle

lemma rnDeriv_obsCondMeasure_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {M : Measure RStar} (hM : M ∈ mnar P) (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    ∀ᵐ x ∂P, (obsCondMeasure M).rnDeriv P x ≤
      (ENNReal.ofReal (M.real (RStar.ofReal '' Set.univ)))⁻¹ := by
  have : IsProbabilityMeasure M := mnar.isProbabilityMeasure hM
  have : IsProbabilityMeasure (obsCondMeasure M) := isProbabilityMeasure_obsCondMeasure M hp
  have hac : obsCondMeasure M ≪ P := obsCondMeasure_absolutelyContinuous hM
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (Measure.measurable_rnDeriv (obsCondMeasure M) P) fun B hB _ ↦ ?_
  rw [setLIntegral_const, ← withDensity_apply _ hB,
    Measure.withDensity_rnDeriv_eq (obsCondMeasure M) P hac]
  simpa [mul_comm] using obsCondMeasure_le_smul hM B

lemma integrable_obsCondMeasure_of_integrable {E : Type*} [NormedAddCommGroup E]
    {P : Measure ℝ} {M : Measure RStar} (hM : M ∈ mnar P)
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) {f : ℝ → E} (hf : Integrable f P) :
    Integrable f (obsCondMeasure M) := by
  have hfin : (ENNReal.ofReal (M.real (RStar.ofReal '' Set.univ)))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hp)
  exact (hf.smul_measure hfin).mono_measure (obsCondMeasure_le_smul hM)

lemma memLp_obsCondMeasure_of_memLp {E : Type*} [NormedAddCommGroup E]
    {P : Measure ℝ} {M : Measure RStar} (hM : M ∈ mnar P)
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) {q : ℝ≥0∞} {f : ℝ → E} (hf : MemLp f q P) :
    MemLp f q (obsCondMeasure M) := by
  have hfin : (ENNReal.ofReal (M.real (RStar.ofReal '' Set.univ)))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hp)
  exact (hf.smul_measure hfin).mono_measure (obsCondMeasure_le_smul hM)

/-- Pushforward of `γ.restrict (univ ×ˢ {true})` along `Prod.fst` equals `p • obsCondMeasure M`. -/
lemma mnar_restrict_true_map_fst {γ : Measure (ℝ × Bool)} [IsProbabilityMeasure γ]
    (hp : 0 < (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2).real (RStar.ofReal '' Set.univ)) :
    let M := γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2
    let p := M.real (RStar.ofReal '' Set.univ)
    (γ.restrict ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool))).map Prod.fst =
      ENNReal.ofReal p • obsCondMeasure M := by
  intro M p
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff measurable_ostar_uncurry.aemeasurable).mpr inferInstance
  refine Measure.ext fun B hB ↦ ?_
  have hmeas_img := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hB
  rw [Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (measurable_fst hB),
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, obsCondMeasure_apply M B, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top, one_mul]
  dsimp only [M]
  rw [Measure.map_apply measurable_ostar_uncurry hmeas_img]
  congr 1
  ext ⟨x, b⟩
  cases b with
  | true => simp [RStar.ofReal_injective.eq_iff]
  | false =>
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
      Set.mem_singleton_iff, Bool.false_eq_true, and_false, ostar_false, false_iff]
    rintro ⟨y, -, hy⟩
    exact RStar.ofReal_ne_star y hy

/-- Fundamental MNAR integral decomposition:
`∫ x, f x ∂P = p * ∫ x, f x ∂obsCondMeasure M + ∫ q in univ ×ˢ {false}, f q.1 ∂γ`. -/
lemma mnar_split_integral {P : Measure ℝ} {γ : Measure (ℝ × Bool)} [IsProbabilityMeasure γ]
    (hfst : γ.map Prod.fst = P)
    (hp : 0 < (γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2).real (RStar.ofReal '' Set.univ))
    {f : ℝ → ℝ} (hf : Integrable f P) :
    let M := γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2
    let p := M.real (RStar.ofReal '' Set.univ)
    ∫ x, f x ∂P = p * (∫ x, f x ∂obsCondMeasure M) +
      ∫ q in (Set.univ : Set ℝ) ×ˢ ({false} : Set Bool), f q.1 ∂γ := by
  intro M p
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff measurable_ostar_uncurry.aemeasurable).mpr inferInstance
  have hcomp_int : Integrable (fun q : ℝ × Bool ↦ f q.1) γ := by
    have hf' : Integrable f (γ.map Prod.fst) := hfst ▸ hf
    exact hf'.comp_measurable measurable_fst
  have hP_eq : ∫ x, f x ∂P = ∫ q : ℝ × Bool, f q.1 ∂γ := by
    rw [← hfst, integral_map measurable_fst.aemeasurable (hfst ▸ hf.aestronglyMeasurable)]
  have hdisj : Disjoint ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool))
      ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)) := by
    rw [Set.disjoint_left]
    rintro ⟨x, b⟩ h1 h2
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at h1 h2
    simp [h1] at h2
  have hunion : ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)) ∪
      ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)) = (Set.univ : Set (ℝ × Bool)) := by
    ext ⟨x, b⟩; cases b <;> simp
  have hm_false : MeasurableSet ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)) :=
    MeasurableSet.univ.prod (.singleton false)
  have hsplit : ∫ q : ℝ × Bool, f q.1 ∂γ =
      (∫ q in (Set.univ : Set ℝ) ×ˢ ({true} : Set Bool), f q.1 ∂γ) +
      (∫ q in (Set.univ : Set ℝ) ×ˢ ({false} : Set Bool), f q.1 ∂γ) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hm_false hcomp_int.integrableOn hcomp_int.integrableOn]
  have htrue_eq : ∫ q in (Set.univ : Set ℝ) ×ˢ ({true} : Set Bool), f q.1 ∂γ =
      p * ∫ x, f x ∂obsCondMeasure M := by
    have hf_ae : AEStronglyMeasurable f
        ((γ.restrict ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool))).map Prod.fst) := by
      rw [mnar_restrict_true_map_fst hp]
      have hM : M ∈ mnar P := by rw [mnar_def]; exact ⟨γ, inferInstance, hfst, rfl⟩
      exact (integrable_obsCondMeasure_of_integrable hM hp hf).aestronglyMeasurable.smul_measure _
    rw [← integral_map measurable_fst.aemeasurable hf_ae, mnar_restrict_true_map_fst hp,
      integral_smul_measure, ENNReal.toReal_ofReal hp.le, smul_eq_mul]
  rw [hP_eq, hsplit, htrue_eq]

lemma mnar_gamma_measureReal_true {γ : Measure (ℝ × Bool)} :
    let M := γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2
    γ.real ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool)) = M.real (RStar.ofReal '' Set.univ) := by
  intro M
  have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ
  rw [measureReal_def, measureReal_def]
  congr 1
  dsimp only [M]
  rw [Measure.map_apply measurable_ostar_uncurry hmeas]
  congr 1
  ext ⟨x, b⟩
  cases b with
  | true => simp
  | false =>
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, Bool.false_eq_true, and_false,
      Set.mem_preimage, ostar_false, false_iff]
    rintro ⟨y, -, hy⟩
    exact RStar.ofReal_ne_star y hy

lemma mnar_gamma_measureReal_false {γ : Measure (ℝ × Bool)} [IsProbabilityMeasure γ] :
    let M := γ.map fun p : ℝ × Bool ↦ ostar p.1 p.2
    γ.real ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)) =
      1 - M.real (RStar.ofReal '' Set.univ) := by
  intro M
  have hcompl : ((Set.univ : Set ℝ) ×ˢ ({false} : Set Bool)) =
      ((Set.univ : Set ℝ) ×ˢ ({true} : Set Bool))ᶜ := by
    ext ⟨x, b⟩; cases b <;> simp
  rw [hcompl, measureReal_compl (MeasurableSet.univ.prod (.singleton true)),
    probReal_univ, mnar_gamma_measureReal_true]

end ObsCondMeasure

/-! ### Reusable Conditional Sample-Mean Coupling Bridge -/

section ObsCondCoupling

private def bernoulliBool (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliBool {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBool p) := ⟨by
  simp only [bernoulliBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩

private def coupleMap {n : ℕ} : (Fin n → Bool) × (Fin n → ℝ) → (Fin n → RStar) :=
  fun bx i ↦ if bx.1 i then RStar.ofReal (bx.2 i) else RStar.star

private lemma measurable_coupleMap {n : ℕ} : Measurable (coupleMap (n := n)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hm_cond : MeasurableSet {bx : (Fin n → Bool) × (Fin n → ℝ) | bx.1 i = true} := by
    change MeasurableSet ((fun bx : (Fin n → Bool) × (Fin n → ℝ) ↦ bx.1 i) ⁻¹' {true})
    exact ((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton true)
  exact Measurable.ite hm_cond
    (RStar.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd)) measurable_const

private lemma lintegral_bernoulliBool {p : ℝ} (f : Bool → ℝ≥0∞) :
    ∫⁻ b : Bool, f b ∂bernoulliBool p =
      ENNReal.ofReal p * f true + ENNReal.ofReal (1 - p) * f false := by
  simp [bernoulliBool]

private lemma map_coupleMap_eq_pi {n : ℕ} (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 0 < M.real (RStar.ofReal '' Set.univ)) :
    let p := M.real (RStar.ofReal '' Set.univ)
    let μB : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ bernoulliBool p
    let μX : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ obsCondMeasure M
    (μB.prod μX).map coupleMap = Measure.pi fun _ : Fin n ↦ M := by
  intro p μB μX
  classical
  have : IsProbabilityMeasure (bernoulliBool p) :=
    isProbabilityMeasure_bernoulliBool measureReal_nonneg measureReal_le_one
  have : IsProbabilityMeasure (obsCondMeasure M) :=
    isProbabilityMeasure_obsCondMeasure M hp
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas_pi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply measurable_coupleMap hmeas_pi]
  have hmeas_pre : MeasurableSet (coupleMap ⁻¹' Set.univ.pi s) :=
    measurable_coupleMap hmeas_pi
  rw [Measure.prod_apply hmeas_pre]
  let g : Fin n → Bool → ℝ≥0∞ := fun i flag ↦
    obsCondMeasure M (if flag = true then RStar.ofReal ⁻¹' s i
      else if RStar.star ∈ s i then Set.univ else ∅)
  have hslice : ∀ b : Fin n → Bool,
      μX (Prod.mk b ⁻¹' (coupleMap ⁻¹' Set.univ.pi s)) = ∏ i : Fin n, g i (b i) := by
    intro b
    have hpre_eq : Prod.mk b ⁻¹' (coupleMap ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i ↦ if b i = true then RStar.ofReal ⁻¹' s i
          else if RStar.star ∈ s i then Set.univ else ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, coupleMap]
      refine forall_congr' fun i ↦ ?_
      cases hbi : b i <;> simp
    rw [hpre_eq, Measure.pi_pi]
  simp_rw [hslice]
  have hg_meas : ∀ i : Fin n, Measurable (g i) := fun _ ↦ measurable_of_finite _
  have hprod := TauCeti.lintegral_fintype_prod_eq_prod
    (μ := fun _ : Fin n ↦ bernoulliBool p) hg_meas
  dsimp only [μB]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lintegral_bernoulliBool (g i)]
  have htrue : ENNReal.ofReal p * obsCondMeasure M (RStar.ofReal ⁻¹' s i) =
      M (s i ∩ RStar.ofReal '' Set.univ) := by
    rw [obsCondMeasure_apply M, ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top, one_mul]
    congr 1
    ext z; cases z <;> simp [RStar.ofReal_injective.eq_iff]
  have hfalse : ENNReal.ofReal (1 - p) *
      obsCondMeasure M (if RStar.star ∈ s i then Set.univ else ∅) =
      M (s i \ RStar.ofReal '' Set.univ) := by
    have hdiff_eq : s i \ RStar.ofReal '' Set.univ =
        if RStar.star ∈ s i then {RStar.star} else ∅ := by
      ext z; cases z <;> split_ifs <;> simp_all
    have hcompl_star : M ({RStar.star} : Set RStar) = ENNReal.ofReal (1 - p) := by
      have h1 := measure_add_measure_compl (μ := M) RStar.measurableSet_singleton_star
      have hcomp : ({RStar.star} : Set RStar)ᶜ = RStar.ofReal '' Set.univ := by
        ext z; cases z <;> simp
      rw [hcomp, measure_univ, ← ofReal_measureReal (μ := M) (s := RStar.ofReal '' Set.univ)] at h1
      have hsub := congrArg (· - ENNReal.ofReal p) h1
      rw [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top, ← ENNReal.ofReal_one] at hsub
      exact hsub.trans (ENNReal.ofReal_sub 1 hp.le).symm
    rw [hdiff_eq]
    by_cases hmem : RStar.star ∈ s i
    · simp only [hmem, ↓reduceIte, measure_univ, mul_one, hcompl_star]
    · simp only [hmem, ↓reduceIte, measure_empty, mul_zero]
  dsimp [g]
  rw [htrue, hfalse, measure_inter_add_sdiff (s i)
    (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr MeasurableSet.univ)]

private lemma obsSet_coupleMap_card {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℝ) :
    (obsSet (coupleMap (b, x))).card = Fintype.card {i : Fin n // b i = true} := by
  rw [obsSet_def, Fintype.card_subtype]
  congr 1
  ext i
  cases hbi : b i <;> simp [coupleMap, hbi]

private lemma xBar_coupleMap_eq {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℝ) :
    xBar (coupleMap (b, x)) =
      (∑ i : {i : Fin n // b i = true}, x i.1) / (Fintype.card {i : Fin n // b i = true} : ℝ) := by
  rw [xBar_def, obsSet_coupleMap_card]
  congr 1
  rw [obsSet_def]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (coupleMap (b, x) i).isReal = true) =
      Finset.univ.filter fun i : Fin n ↦ b i = true := by
    ext i; cases hbi : b i <;> simp [coupleMap, hbi]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun (j : {i : Fin n // b i = true}) _ ↦ j.1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  · intro j₁ _ j₂ _ h; exact Subtype.ext h
  · intro i hi
    exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · intro j _; simp [coupleMap, j.2]

/-- Reusable conditional sample-mean coupling bridge: if the sample mean of `k ≥ 1` i.i.d. draws
from `obsCondMeasure M` deviates from its mean by more than `r k` with probability at most `β`,
then under `M^{\otimes n}`, `{z | 0 < pHat z ∧ r (obsSet z).card < |xBar z - μY|}` has probability
at most `β`. -/
lemma pi_prob_xBar_bad_le {n : ℕ} (M : Measure RStar) [IsProbabilityMeasure M]
    (hp : 0 < M.real (RStar.ofReal '' Set.univ))
    (r : ℕ → ℝ) (β : ℝ)
    (hcond : ∀ (κ : Type) [Fintype κ] [Nonempty κ],
      (Measure.pi fun _ : κ ↦ obsCondMeasure M)
        {y : κ → ℝ | r (Fintype.card κ) <
          |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - ∫ x, x ∂obsCondMeasure M|} ≤
        ENNReal.ofReal β) :
    (Measure.pi fun _ : Fin n ↦ M)
      {z : Fin n → RStar | 0 < pHat z ∧
        r (obsSet z).card < |xBar z - ∫ x, x ∂obsCondMeasure M|} ≤ ENNReal.ofReal β := by
  let p := M.real (RStar.ofReal '' Set.univ)
  let μB : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ bernoulliBool p
  let μX : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ obsCondMeasure M
  have : IsProbabilityMeasure (bernoulliBool p) :=
    isProbabilityMeasure_bernoulliBool measureReal_nonneg measureReal_le_one
  have : IsProbabilityMeasure (obsCondMeasure M) := isProbabilityMeasure_obsCondMeasure M hp
  let μY : ℝ := ∫ x, x ∂obsCondMeasure M
  let S : Set (Fin n → RStar) :=
    {z : Fin n → RStar | 0 < pHat z ∧ r (obsSet z).card < |xBar z - μY|}
  have hmS : MeasurableSet S := by
    have h1 : MeasurableSet {z : Fin n → RStar | 0 < pHat z} := measurable_pHat measurableSet_Ioi
    have hcard_meas : Measurable (fun z : Fin n → RStar ↦ r (obsSet z).card) := by
      have heq : (fun z : Fin n → RStar ↦ r (obsSet z).card) =
          fun z ↦ ∑ k : Fin (n + 1),
            if (obsSet z).card = k.1 then r k.1 else 0 := by
        ext z
        rw [Finset.sum_eq_single ⟨(obsSet z).card, Nat.lt_succ_of_le
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩]
        · simp
        · intro k _ hk
          have hne : (obsSet z).card ≠ k.1 := fun heq ↦ hk (Fin.ext heq.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      have hcard_set : MeasurableSet {z : Fin n → RStar | (obsSet z).card = k.1} := by
        by_cases hn : n = 0
        · subst hn
          have hk0 : k.1 = 0 := Nat.lt_one_iff.mp k.2
          have hU : {z : Fin 0 → RStar | (obsSet z).card = k.1} = Set.univ := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hk0, obsSet_def]
            simp
          rw [hU]; exact MeasurableSet.univ
        · have hEq : {z : Fin n → RStar | (obsSet z).card = k.1} =
              {z : Fin n → RStar | pHat z = (k.1 : ℝ) / n} := by
            ext z
            simp only [Set.mem_ofPred_eq, pHat_def]
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
            constructor
            · intro h; rw [h]
            · intro h
              have hcast : ((obsSet z).card : ℝ) = (k.1 : ℝ) := by
                have := congrArg (· * (n : ℝ)) h
                rwa [div_mul_cancel₀ _ hn_ne, div_mul_cancel₀ _ hn_ne] at this
              exact_mod_cast hcast
          rw [hEq]
          exact measurable_pHat (measurableSet_singleton _)
      exact Measurable.ite hcard_set measurable_const measurable_const
    have h2 : MeasurableSet {z : Fin n → RStar | r (obsSet z).card < |xBar z - μY|} :=
      measurableSet_lt hcard_meas
        (continuous_abs.measurable.comp (measurable_xBar.sub measurable_const))
    exact h1.inter h2
  have hmPre : MeasurableSet (coupleMap ⁻¹' S) := measurable_coupleMap hmS
  rw [← map_coupleMap_eq_pi M hp, Measure.map_apply measurable_coupleMap hmS,
    Measure.prod_apply hmPre]
  have hslice : ∀ b : Fin n → Bool,
      μX (Prod.mk b ⁻¹' (coupleMap ⁻¹' S)) ≤ ENNReal.ofReal β := by
    intro b
    let κ := {i : Fin n // b i = true}
    by_cases hk0 : Fintype.card κ = 0
    · have hempty : Prod.mk b ⁻¹' (coupleMap ⁻¹' S) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hpHat_pos, -⟩
        rw [pHat_def, obsSet_coupleMap_card, hk0] at hpHat_pos
        simp at hpHat_pos
      rw [hempty, measure_empty]
      exact bot_le
    · have : Nonempty κ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hk0)
      let emb : κ ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
      have hmp := TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin n ↦ obsCondMeasure M) emb
      let T : Set (κ → ℝ) :=
        {y : κ → ℝ | r (Fintype.card κ) < |(∑ i : κ, y i) / (Fintype.card κ : ℝ) - μY|}
      have hmT : MeasurableSet T :=
        ((continuous_abs.measurable.comp
          (((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _).sub
            measurable_const))) measurableSet_Ioi
      have hsub : Prod.mk b ⁻¹' (coupleMap ⁻¹' S) ⊆
          (fun x : Fin n → ℝ ↦ fun i : κ ↦ x (emb i)) ⁻¹' T := by
        intro x hx
        rcases hx with ⟨-, hdev⟩
        rw [obsSet_coupleMap_card, xBar_coupleMap_eq] at hdev
        exact hdev
      calc
        μX (Prod.mk b ⁻¹' (coupleMap ⁻¹' S))
          ≤ μX ((fun x : Fin n → ℝ ↦ fun i : κ ↦ x (emb i)) ⁻¹' T) := measure_mono hsub
        _ = (Measure.pi fun _ : κ ↦ obsCondMeasure M) T := by
            rw [← Measure.map_apply hmp.measurable hmT, hmp.map_eq]
        _ ≤ ENNReal.ofReal β := hcond κ
  calc
    ∫⁻ b, μX (Prod.mk b ⁻¹' (coupleMap ⁻¹' S)) ∂μB
      ≤ ∫⁻ _, ENNReal.ofReal β ∂μB := lintegral_mono hslice
    _ = ENNReal.ofReal β := by simp [measure_univ]

end ObsCondCoupling

end Papers.arxiv_2609_28336
