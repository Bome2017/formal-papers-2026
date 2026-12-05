module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Simnacher, Georg Keilbar, Benjamin
   König, Christoph Lippert, Sonja Greven, "Embedded Conditional Independence Tests for Large
   Language Model Generated Text with an Application to German Parliament Speeches",
   arXiv:2609.00946 (v1), https://arxiv.org/abs/2609.00946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00946.ECITDefs

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Conditional Mean Independence Transfer and Mean eCIT Validity

Subsection 3.2 (`\label{subsec:cond_mean_indep}`, L515-744) of `cit_for_llms.tex`: CI-to-CMI null
class inclusion, integrability carry-over, and strictness; Assumptions 11 and 13, Theorems 12 and
14, regression coincidence and factorization criteria, mean eCIT validity, Corollary 15, and
uniform asymptotic validity transfer (see `CategoricalEquiv.lean` for Remark 16).

## Main declarations

* `Papers.arxiv_2609_00946.mem_embeddedMeanNullClass_of_mem_embeddedNullClass`,
  `exists_mem_embeddedMeanNullClass_not_embeddedNullClass`
* `Papers.arxiv_2609_00946.textNull_imp_xEmbeddedMeanNull`,
  `xEmbeddedMeanNull_imp_embeddedMeanNull`, `meanSufficientZ_iff_condExp_eq`,
  `meanSufficientZ_of_factor_through`
* `Papers.arxiv_2609_00946.isValidECIT_of_isValidCIT_mean`,
  `isValidECIT_of_isValidCIT_mean_product`, `limsup_sSup_ecitRejectProb_le_of_uniform_asymptotic`

## Source correspondence

* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Subsection 3.2 (`\label{subsec:cond_mean_indep}`,
  L515-727, L741-743): `ass:beta-mean`, `thm:beta-mean`, `ass:mean-gamma`, `thm:mean-transfer`,
  and `cor:mean-iid`.

## Formalization Notes

* In L680-681, $\mathbb{E}[Y_i \mid Z^{\omega_Z,n}, \hat\theta] = \mathbb{E}[m_i \mid
  Z^{\omega_Z,n}, \hat\theta]$ ($m_i := \mathbb{E}[Y_i \mid Z^n, \hat\beta]$) relies on Step 2 of
  Theorem 14 ($\mathbb{E}[Y_i \mid Z^n, \hat\theta] = m_i$ a.s.); under Assumptions 11 and 13
  alone outside $H_0^{\omega_X,\mathrm{mean}}$ (e.g. in-sample $\hat\gamma = X^{\omega_X}$ when
  $X^{\omega_X} = Y$), it need not hold (`exists_condExp_embZ_ne_condExp_m`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2609_00946

section PrivateHelpers
private lemma measurable_pi_eval_comap {n : ℕ} {Ω α : Type*} [MeasurableSpace α]
    (f : Ω → Fin n → α) (i : Fin n) :
    Measurable[(MeasurableSpace.pi : MeasurableSpace (Fin n → α)).comap f] (fun ω ↦ f ω i) :=
  (measurable_pi_apply i).comp (Measurable.of_comap_le le_rfl)
private lemma measurable_projX {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] : Measurable fun s : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ fun j ↦ (s j).1 :=
  measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)
private lemma measurable_projY {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] : Measurable fun s : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ fun j ↦ (s j).2.1 :=
  measurable_pi_iff.mpr fun j ↦ (measurable_fst.comp measurable_snd).comp (measurable_pi_apply j)
private lemma measurable_projZ {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] : Measurable fun s : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ fun j ↦ (s j).2.2 :=
  measurable_pi_iff.mpr fun j ↦ (measurable_snd.comp measurable_snd).comp (measurable_pi_apply j)

private lemma integrable_fst_compProd {n K : ℕ} {𝒳 𝒵 Θ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSpace Θ]
    {PS : Measure (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵)} [IsProbabilityMeasure PS]
    {κ : Kernel (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵) Θ} [IsMarkovKernel κ]
    (h_int : ∀ i : Fin n, Integrable (fun s ↦ (s i).2.1) PS) (i : Fin n) :
    Integrable (fun p : (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵) × Θ ↦ (p.1 i).2.1)
      (PS ⊗ₘ κ) :=
  (integrable_map_measure ((measurable_fst.comp measurable_snd).comp
    (measurable_pi_apply i)).aestronglyMeasurable measurable_fst.aemeasurable).mp
    (Measure.fst_compProd PS κ ▸ h_int i)

private noncomputable def unifFour : Measure (Fin 4) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
private lemma isProb_unifFour : IsProbabilityMeasure unifFour := ⟨by
  simp only [unifFour, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [one_div, show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num, ENNReal.inv_mul_cancel] <;> simp⟩
private lemma unifFour_sing (k : Fin 4) : unifFour {k} = 1 / 4 := by
  fin_cases k <;>
    · simp only [unifFour, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
      norm_num
private lemma unifFour_apply (A : Set (Fin 4)) :
    unifFour A = (1 / 4 : ℝ≥0∞) * ∑ k : Fin 4, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) k := by
  rw [← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet A),
    lintegral_fintype]
  simp_rw [unifFour_sing, mul_comm _ (1 / 4 : ℝ≥0∞), ← Finset.mul_sum]; rfl
private lemma unifFour_map_real {α : Type*} [MeasurableSpace α] (Φ : Fin 4 → α) {t : Set α}
    (ht : MeasurableSet t) :
    (unifFour.map Φ).real t =
      ((1 / 4 : ℝ≥0∞) * ((Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) 0 +
        (Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) 1 + (Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) 2 +
        (Φ ⁻¹' t).indicator (fun _ ↦ (1 : ℝ≥0∞)) 3)).toReal := by
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _) ht, unifFour_apply,
    Fin.sum_univ_four]

private lemma integral_unifFour {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 4 → E) : ∫ k, f k ∂unifFour = (1 / 4 : ℝ) • ∑ k : Fin 4, f k := by
  have : IsProbabilityMeasure unifFour := isProb_unifFour
  rw [integral_fintype (Integrable.of_finite (μ := unifFour) (f := f))]
  have hr : ∀ k : Fin 4, unifFour.real {k} = 1 / 4 := fun k ↦ by
    rw [measureReal_def, unifFour_sing]; norm_num
  simp_rw [hr, ← Finset.smul_sum]

private lemma comap_subsing_bot {Ω α : Type*} [Subsingleton α] [mα : MeasurableSpace α]
    (f : Ω → α) : mα.comap f = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨u, -, rfl⟩
  by_cases h : (f ⁻¹' u).Nonempty
  · rcases h with ⟨ω₀, hω₀⟩
    have hu : f ⁻¹' u = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
      simpa [Subsingleton.elim (f ω) (f ω₀)] using hω₀
    rw [hu]; exact @MeasurableSet.univ _ ⊥
  · rw [Set.not_nonempty_iff_eq_empty.mp h]; exact @MeasurableSet.empty _ ⊥

private lemma condExp_eq_of_le_eq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : @Measure Ω mΩ} [IsFiniteMeasure P] {f g : Ω → E}
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) (hfg : P[f | m₂] =ᵐ[P] g)
    (hg_sm : StronglyMeasurable[m₁] g) (hg_int : Integrable g P) : P[f | m₁] =ᵐ[P] g :=
  ((condExp_condExp_of_le hm₁₂ hm₂).symm.trans (condExp_congr_ae hfg)).trans
    (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (hm₁₂.trans hm₂) hg_sm hg_int))

private lemma measurable_decide_le (α : ℝ) : Measurable fun u : ℝ ↦ decide (u ≤ α) :=
  measurable_to_countable' fun b ↦ by
    cases b
    · convert (measurableSet_Iic (a := α)).compl using 1; ext u; simp
    · convert measurableSet_Iic (a := α) using 1; ext u; simp

private lemma comap_prodMk_eq {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (f : Ω → α) (g : Ω → β) :
    (inferInstance : MeasurableSpace (α × β)).comap (fun ω ↦ (f ω, g ω)) =
      mα.comap f ⊔ mβ.comap g := MeasurableSpace.comap_prodMk f g

private lemma comap_embed_le {n : ℕ} {Ω 𝒜 ℬ ℭ : Type*} [MeasurableSpace 𝒜]
    [mℬ : MeasurableSpace ℬ] [MeasurableSpace ℭ] {ωA : 𝒜 × ℬ → ℭ} (hωA : Measurable ωA)
    (A : Ω → Fin n → 𝒜) (B : Ω → ℬ) :
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → ℭ)).comap fun ω j ↦ ωA (A ω j, B ω)) ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒜)).comap A ⊔ mℬ.comap B := by
  rw [← comap_prodMk_eq A B]
  exact comap_comp_le (measurable_pi_iff.mpr fun j ↦
    hωA.comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd))
    (fun ω ↦ (A ω, B ω))

private lemma not_ci_subsing_Z {n : ℕ} {𝔛 𝒴 𝔗 : Type*} [MeasurableSpace 𝔛] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝔗] [Subsingleton 𝔗] {Q : Measure (Fin n → 𝔛 × 𝒴 × 𝔗)}
    [IsProbabilityMeasure Q] {t₁ t₂ : Set (Fin n → 𝔛 × 𝒴 × 𝔗)}
    (ht₁ : MeasurableSet[(MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
      fun s i ↦ (s i).1] t₁)
    (ht₂ : MeasurableSet[(MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap
      fun s i ↦ (s i).2.1] t₂)
    (hne : Q.real (t₁ ∩ t₂) ≠ Q.real t₁ * Q.real t₂) :
    ¬ SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap fun s i ↦ (s i).2.2)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun s i ↦ (s i).1)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun s i ↦ (s i).2.1) Q := by
  intro hCI
  rw [comap_subsing_bot] at hCI
  have hbot : ∀ {u : Set (Fin n → 𝔛 × 𝒴 × 𝔗)}, MeasurableSet u →
      Q[u.indicator (fun _ ↦ (1 : ℝ)) | ⊥] = fun _ ↦ Q.real u := fun hu ↦ by
    rw [condExp_bot]; funext _; exact integral_indicator_one hu
  have h_ae := hCI ht₁ ht₂
  rw [hbot ((measurable_projX.comap_le _ ht₁).inter (measurable_projY.comap_le _ ht₂)),
    hbot (measurable_projX.comap_le _ ht₁), hbot (measurable_projY.comap_le _ ht₂)] at h_ae
  rcases h_ae.exists with ⟨_, hs⟩; exact hne hs

private lemma map_unifFour_mem_meanNull {n K : ℕ} {𝔛 𝔗 : Type*} [MeasurableSpace 𝔛]
    [MeasurableSpace 𝔗] (Ψ : Fin 4 → Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)
    (c : EuclideanSpace ℝ (Fin K))
    (h03 : (fun j ↦ (Ψ 0 j).1, fun j ↦ (Ψ 0 j).2.2) = (fun j ↦ (Ψ 3 j).1, fun j ↦ (Ψ 3 j).2.2))
    (h12 : (fun j ↦ (Ψ 1 j).1, fun j ↦ (Ψ 1 j).2.2) = (fun j ↦ (Ψ 2 j).1, fun j ↦ (Ψ 2 j).2.2))
    (hs03 : ∀ i : Fin n, (Ψ 0 i).2.1 + (Ψ 3 i).2.1 = c + c)
    (hs12 : ∀ i : Fin n, (Ψ 1 i).2.1 + (Ψ 2 i).2.1 = c + c) :
    unifFour.map Ψ ∈ EmbeddedMeanNullClass n K 𝔛 𝔗 := by
  have : IsProbabilityMeasure unifFour := isProb_unifFour
  have hΨ : Measurable Ψ := measurable_of_countable _
  have hQ : IsProbabilityMeasure (unifFour.map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).mpr inferInstance
  have hpY : ∀ i : Fin n,
      Measurable fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ (s i).2.1 :=
    fun i ↦ (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i)
  have h_int : ∀ i : Fin n, Integrable
      (fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ (s i).2.1) (unifFour.map Ψ) := fun i ↦
    (integrable_map_measure (hpY i).aestronglyMeasurable hΨ.aemeasurable).mpr Integrable.of_finite
  refine mem_condExpMeanSampleNullSet_iff.mpr ⟨hQ, h_int, fun i ↦ ?_⟩
  have hmXZ : ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun s j ↦ (s j).1) ⊔
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap fun s j ↦ (s j).2.2) ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)) :=
    sup_le measurable_projX.comap_le measurable_projZ.comap_le
  have h_set : ∀ ⦃t : Set (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)⦄,
      MeasurableSet[((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun s j ↦ (s j).1) ⊔
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap fun s j ↦ (s j).2.2)] t →
        ∫ s in t, c ∂(unifFour.map Ψ) = ∫ s in t, (s i).2.1 ∂(unifFour.map Ψ) := by
    intro t ht
    let A : Set (Fin 4) := Ψ ⁻¹' t
    have hA : ∀ k l : Fin 4,
        (fun j ↦ (Ψ k j).1, fun j ↦ (Ψ k j).2.2) = (fun j ↦ (Ψ l j).1, fun j ↦ (Ψ l j).2.2) →
        (k ∈ A ↔ l ∈ A) := fun k l hkl ↦ by
      rw [← comap_prodMk_eq (fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ fun j ↦ (s j).1)
        (fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ fun j ↦ (s j).2.2)] at ht
      rcases ht with ⟨u, -, rfl⟩; change (fun j ↦ (Ψ k j).1, fun j ↦ (Ψ k j).2.2) ∈ u ↔
        (fun j ↦ (Ψ l j).1, fun j ↦ (Ψ l j).2.2) ∈ u; rw [hkl]
    have hA03 := hA 0 3 h03; have hA12 := hA 1 2 h12
    rw [setIntegral_map (hmXZ t ht) stronglyMeasurable_const.aestronglyMeasurable hΨ.aemeasurable,
      setIntegral_map (hmXZ t ht) (hpY i).aestronglyMeasurable hΨ.aemeasurable,
      ← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _),
      ← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _),
      integral_unifFour, integral_unifFour, Fin.sum_univ_four, Fin.sum_univ_four]
    congr 1; change A.indicator (fun _ ↦ c) 0 + A.indicator (fun _ ↦ c) 1 +
        A.indicator (fun _ ↦ c) 2 + A.indicator (fun _ ↦ c) 3 =
      A.indicator (fun k ↦ (Ψ k i).2.1) 0 + A.indicator (fun k ↦ (Ψ k i).2.1) 1 +
        A.indicator (fun k ↦ (Ψ k i).2.1) 2 + A.indicator (fun k ↦ (Ψ k i).2.1) 3
    by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;>
      simp only [Set.indicator, ← hA03, ← hA12, h0, h1, ↓reduceIte, add_zero, zero_add]
    · calc c + c + c + c = (c + c) + (c + c) := by abel
        _ = ((Ψ 0 i).2.1 + (Ψ 3 i).2.1) + ((Ψ 1 i).2.1 + (Ψ 2 i).2.1) := by rw [hs03 i, hs12 i]
        _ = (Ψ 0 i).2.1 + (Ψ 1 i).2.1 + (Ψ 2 i).2.1 + (Ψ 3 i).2.1 := by abel
    · exact (hs03 i).symm
    · exact (hs12 i).symm
  have hZ_le : ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
      fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ fun j ↦ (s j).2.2) ≤
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap fun s j ↦ (s j).1) ⊔
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap fun s j ↦ (s j).2.2) :=
    le_sup_right
  exact (ae_eq_condExp_of_forall_setIntegral_eq (μ := unifFour.map Ψ) hmXZ (h_int i)
    (fun _ _ _ ↦ (integrable_const c).integrableOn) (fun t ht _ ↦ h_set ht)
    stronglyMeasurable_const.aestronglyMeasurable).symm.trans
    (ae_eq_condExp_of_forall_setIntegral_eq (μ := unifFour.map Ψ) measurable_projZ.comap_le
      (h_int i) (fun _ _ _ ↦ (integrable_const c).integrableOn) (fun t ht _ ↦ h_set (hZ_le t ht))
      stronglyMeasurable_const.aestronglyMeasurable)

private lemma isProb_of_textNull {n : ℕ} {𝒳 𝒴 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] {PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)}
    (hPS : PS ∈ TextNullClass n 𝒳 𝒴 𝒵) : IsProbabilityMeasure PS := by
  rcases hPS with ⟨P0, hP0, rfl⟩
  have : IsProbabilityMeasure P0 := (mem_condIndepNullSet_iff.mp hP0).1; infer_instance

private lemma nonempty_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h; rw [not_nonempty_iff] at h
  exact one_ne_zero ((measure_univ (μ := μ)).symm.trans (by simp [Set.univ_eq_empty_iff.mpr h]))

end PrivateHelpers

section MeanNullInclusionsAndStrictness

/-- Every sample law `Q ∈ EmbeddedNullClass` with coordinatewise integrable `Y_i` lies in
`EmbeddedMeanNullClass` ($\mathcal{P}_0^\omega \cap \{Q : \mathbb{E}_Q\|Y_i\| < \infty\} \subseteq
\mathcal{P}_0^{\omega,\mathrm{mean}}$, L538). -/
theorem mem_embeddedMeanNullClass_of_mem_embeddedNullClass {n K : ℕ} {𝔛 𝔗 : Type*}
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {Q : Measure (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)}
    (hQ : Q ∈ EmbeddedNullClass n 𝔛 (EuclideanSpace ℝ (Fin K)) 𝔗)
    (h_int : ∀ i : Fin n,
      Integrable (fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ (s i).2.1) Q) :
    Q ∈ EmbeddedMeanNullClass n K 𝔛 𝔗 := by
  rcases (mem_sampleCondIndepNullSet_iff.mp hQ) with ⟨hQ_prob, hCI⟩
  exact mem_condExpMeanSampleNullSet_iff.mpr ⟨hQ_prob, h_int, fun i ↦
    condExp_comp_eq_of_condIndep measurable_projX measurable_projY measurable_projZ hCI
      (measurable_pi_apply i).stronglyMeasurable (h_int i)⟩

/-- Because `embedSample` transforms only `X` and `Z`, coordinatewise integrability of `Y_i` under
`P` carries over unchanged to `embedSample ωX ωZ (S ω) (β_hat ω) (γ_hat ω)` (L538). -/
theorem integrable_embedSample_of_integrable {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} (β_hat : Ω → ℬ) (γ_hat : Ω → 𝒞)
    (h_int : ∀ i : Fin n, Integrable (fun ω ↦ (S ω i).2.1) P) :
    ∀ i : Fin n, Integrable (fun ω ↦ (embedSample ωX ωZ (S ω) (β_hat ω) (γ_hat ω) i).2.1) P :=
  h_int

/-- Standing integrability carry-over to regular conditional laws (L538): if each `Y_i` is
integrable under `P`, then for any regular conditional distribution `κ` of `S^ω` given `θ_hat`,
the `Y_i`-coordinates are integrable under `κ θ` for `(P.map θ_hat)`-a.e. `θ`. -/
theorem ae_integrable_condDistrib_of_integrable {n K : ℕ} {Ω Θ 𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {P : Measure Ω} [IsFiniteMeasure P] {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    {θ_hat : Ω → Θ} {κ : Kernel Θ (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ embedSample ωX ωZ (S ω) (β_hat ω) (γ_hat ω)) θ_hat κ P)
    (h_int : ∀ i : Fin n, Integrable (fun ω ↦ (S ω i).2.1) P) :
    ∀ᵐ θ ∂(P.map θ_hat), ∀ i : Fin n,
      Integrable (fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ (s i).2.1) (κ θ) := by
  have : IsFiniteMeasure (P.map θ_hat) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hκ.aemeasurable_fst MeasurableSet.univ]
    exact measure_lt_top P _⟩
  rw [ae_all_iff]; intro i
  have hpY : Measurable fun s : Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ (s i).2.1 :=
    (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i)
  refine ((Measure.integrable_compProd_iff
    (hpY.comp measurable_snd).aestronglyMeasurable).mp ?_).1
  rw [← hκ.map_eq]
  exact (integrable_map_measure (hpY.comp measurable_snd).aestronglyMeasurable
    hκ.aemeasurable).mpr (h_int i)

/-- Whenever a regular conditional distribution `κ` of `S^ω` given `θ_hat` satisfies
`EmbeddedNull` and `Y_i` are integrable under `P`, `κ` also satisfies `EmbeddedMeanNull`
($H_0^\omega \implies H_0^{\omega,\mathrm{mean}}$, L538). -/
theorem embeddedMeanNull_of_embeddedNull {n K : ℕ} {Ω Θ 𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {P : Measure Ω} [IsFiniteMeasure P] {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    {θ_hat : Ω → Θ} {κ : Kernel Θ (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib (fun ω ↦ embedSample ωX ωZ (S ω) (β_hat ω) (γ_hat ω)) θ_hat κ P)
    (h_int : ∀ i : Fin n, Integrable (fun ω ↦ (S ω i).2.1) P)
    (h_null : EmbeddedNull κ θ_hat P) : EmbeddedMeanNull κ θ_hat P := by
  filter_upwards [h_null, ae_integrable_condDistrib_of_integrable hκ h_int] with θ hθ hθ_int
  exact mem_embeddedMeanNullClass_of_mem_embeddedNullClass hθ hθ_int

/-- Strictness of the conditional mean null class ($\mathcal{P}_0^{\omega,\mathrm{mean}} \setminus
\mathcal{P}_0^\omega \neq \emptyset$, L539): on `n = 1, K = 1`, the law giving `(X, Y) = (0, 0)`
probability `1/2`, `(1, 1)` probability `1/4`, and `(1, -1)` probability `1/4` (with `Z = ()`) has
zero conditional mean given `(X, Z)` and given `Z`, yet `X` and `Y` are dependent. -/
theorem exists_mem_embeddedMeanNullClass_not_embeddedNullClass :
    ∃ Q : Measure (Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) × Unit),
      Q ∈ EmbeddedMeanNullClass 1 1 ℝ Unit ∧
        Q ∉ EmbeddedNullClass 1 ℝ (EuclideanSpace ℝ (Fin 1)) Unit := by
  let e1 : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun r ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ r
  let Φ : Fin 4 → Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) × Unit := fun k _ ↦
    match k with | 0 => (0, 0, ()) | 1 => (1, e1 1, ()) | 2 => (1, e1 (-1), ()) | 3 => (0, 0, ())
  have : IsProbabilityMeasure unifFour := isProb_unifFour
  refine ⟨unifFour.map Φ, map_unifFour_mem_meanNull Φ 0 rfl rfl (fun _ ↦ by simp [Φ])
      (fun _ ↦ by ext j; simp [Φ, e1]), ?_⟩
  rw [mem_sampleCondIndepNullSet_iff]; rintro ⟨-, hCI⟩
  have : IsProbabilityMeasure (unifFour.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  let t₁ : Set (Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) × Unit) := {s | (s 0).1 = 0}
  let t₂ : Set (Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) × Unit) := {s | (s 0).2.1 = 0}
  refine not_ci_subsing_Z (t₁ := t₁) (t₂ := t₂)
    ⟨_, (measurable_pi_apply 0) (measurableSet_singleton 0), rfl⟩
    ⟨_, (measurable_pi_apply 0) (measurableSet_singleton 0), rfl⟩ ?_ hCI
  have ht₁ : MeasurableSet t₁ :=
    (measurable_fst.comp (measurable_pi_apply 0)) (measurableSet_singleton 0)
  have ht₂ : MeasurableSet t₂ :=
    ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply 0))
      (measurableSet_singleton 0)
  have h1n : e1 1 ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num [e1] at this
  have h2n : e1 (-1) ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; norm_num [e1] at this
  rw [unifFour_map_real Φ (ht₁.inter ht₂), unifFour_map_real Φ ht₁, unifFour_map_real Φ ht₂]
  simp [t₁, t₂, Φ, h1n, h2n]; norm_num

end MeanNullInclusionsAndStrictness

section Assumption11AndTheorem12

/-- Conditional independence $\hat\beta \perp Y^n \mid (X, Z)^n$ together with coordinatewise
integrability implies **Assumption 11 (`ass:beta-mean`, L561)**. -/
theorem betaMeanNoCondDep_of_condIndep {n K : ℕ} {Ω 𝒳 𝒵 ℬ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    {P : Measure Ω} [IsFiniteMeasure P]
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ}
    (hS : Measurable S) (hβ : Measurable β_hat)
    (hCI : SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒳)).comap (fun ω j ↦ (S ω j).1) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2))
      (mℬ.comap β_hat)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → EuclideanSpace ℝ (Fin K))).comap
        fun ω j ↦ (S ω j).2.1) P)
    (h_int : ∀ i : Fin n, Integrable (fun ω ↦ (S ω i).2.1) P) : BetaMeanNoCondDep S β_hat P := by
  intro i
  have h_comap := comap_prodMk_eq (fun ω j ↦ (S ω j).1) (fun ω j ↦ (S ω j).2.2)
  have hCI' : SubsigmaCondIndep
      ((inferInstance : MeasurableSpace ((Fin n → 𝒳) × (Fin n → 𝒵))).comap
        fun ω ↦ (fun j ↦ (S ω j).1, fun j ↦ (S ω j).2.2)) (mℬ.comap β_hat)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → EuclideanSpace ℝ (Fin K))).comap
        fun ω j ↦ (S ω j).2.1) P := by rwa [h_comap]
  have hce := condExp_comp_eq_of_condIndep hβ (Y := fun ω j ↦ (S ω j).2.1)
    (Z := fun ω ↦ (fun j ↦ (S ω j).1, fun j ↦ (S ω j).2.2)) (measurable_projY.comp hS)
    ((measurable_projX.comp hS).prodMk (measurable_projZ.comp hS)) hCI'
    (measurable_pi_apply i).stronglyMeasurable (h_int i)
  rwa [h_comap, sup_comm] at hce

/-- Whenever $\hat\beta$ is measurable with respect to $\sigma(X^n, Z^n)$, **Assumption 11
(`ass:beta-mean`, L561)** holds automatically. -/
theorem betaMeanNoCondDep_of_measurable_XZ {n K : ℕ} {Ω 𝒳 𝒵 ℬ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ} {P : Measure Ω}
    (h_le : mℬ.comap β_hat ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒳)).comap (fun ω j ↦ (S ω j).1) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2)) :
    BetaMeanNoCondDep S β_hat P := fun _ ↦ by rw [sup_of_le_left h_le]

/-- Whenever $\hat\beta$ is independent of the sample $S$ and $Y_i$ are integrable,
**Assumption 11 (`ass:beta-mean`, L561)** holds. -/
theorem betaMeanNoCondDep_of_indep {n K : ℕ} {Ω 𝒳 𝒵 ℬ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ}
    (hS : Measurable S) (hβ : Measurable β_hat) (h_indep : IndepFun β_hat S P)
    (h_int : ∀ i : Fin n, Integrable (fun ω ↦ (S ω i).2.1) P) : BetaMeanNoCondDep S β_hat P := by
  have h_wu := condIndep_weak_union_right (mΩ := mΩ) hβ hS
    (measurable_projX.prodMk measurable_projZ) bot_le
    (subsigmaCondIndep_of_indepFun hβ hS h_indep)
  rw [bot_sup_eq] at h_wu
  change SubsigmaCondIndep ((inferInstance : MeasurableSpace ((Fin n → 𝒳) × (Fin n → 𝒵))).comap
    fun ω ↦ (fun j ↦ (S ω j).1, fun j ↦ (S ω j).2.2)) _ _ _ at h_wu
  rw [comap_prodMk_eq (fun ω j ↦ (S ω j).1) (fun ω j ↦ (S ω j).2.2)] at h_wu
  exact betaMeanNoCondDep_of_condIndep hS hβ (h_wu.mono_right (comap_comp_le measurable_projY S))
    h_int

private lemma condExp_xEmb_eq_of_sample_ci {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝔛 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ] [MeasurableSpace 𝔛]
    {P : Measure Ω} [IsFiniteMeasure P] {ωX : 𝒳 × ℬ → 𝔛}
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ}
    (hωX : Measurable ωX) (hS : Measurable S) (hβ : Measurable β_hat)
    (hCI : SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω j ↦ (S ω j).2.2)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒳)).comap fun ω j ↦ (S ω j).1)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → EuclideanSpace ℝ (Fin K))).comap
        fun ω j ↦ (S ω j).2.1) P)
    (h_int : ∀ i : Fin n, Integrable (fun ω ↦ (S ω i).2.1) P)
    (h_beta : BetaMeanNoCondDep S β_hat P) (i : Fin n) :
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
            (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat]
      =ᵐ[P] P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω j ↦ (S ω j).2.2] ∧
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat]
      =ᵐ[P] P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω j ↦ (S ω j).2.2] := by
  have hm_emb_le :
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
        mℬ.comap β_hat ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒳)).comap (fun ω j ↦ (S ω j).1) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
        mℬ.comap β_hat :=
    sup_le (sup_le ((comap_embed_le hωX (fun ω j ↦ (S ω j).1) β_hat).trans
      (sup_le (le_sup_of_le_left le_sup_left) le_sup_right))
      (le_sup_of_le_left le_sup_right)) le_sup_right
  have hm_full_le :
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒳)).comap (fun ω j ↦ (S ω j).1) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
        mℬ.comap β_hat ≤ mΩ :=
    sup_le (sup_le (measurable_projX.comp hS).comap_le (measurable_projZ.comp hS).comap_le)
      hβ.comap_le
  have h_step3 := condExp_eq_of_le_eq (mΩ := mΩ) hm_emb_le hm_full_le
    ((h_beta i).trans (condExp_comp_eq_of_condIndep (measurable_projX.comp hS)
      (measurable_projY.comp hS) (measurable_projZ.comp hS) hCI
      (measurable_pi_apply i).stronglyMeasurable (h_int i)))
    (stronglyMeasurable_condExp.mono (le_sup_of_le_left le_sup_right)) integrable_condExp
  exact ⟨h_step3, condExp_eq_of_le_eq (mΩ := mΩ)
    (sup_le (le_sup_of_le_left le_sup_right) le_sup_right) (hm_emb_le.trans hm_full_le) h_step3
    (stronglyMeasurable_condExp.mono le_sup_left) integrable_condExp⟩

/-- **Theorem 12 (`thm:beta-mean`, L563-600), conditional-expectation form on i.i.d. samples**: if
the rows of `S` form an i.i.d. sample from `ν ∈ CondIndepNullSet 𝒳 (EuclideanSpace ℝ (Fin K)) 𝒵`
with `𝔼_ν ‖Y‖ < ∞` and `BetaMeanNoCondDep S β_hat P` holds, then for every `i : Fin n`, both
`𝔼[Y_i | X^{ω_X,n}, Z^n, β_hat]` and `𝔼[Y_i | Z^n, β_hat]` equal `𝔼[Y_i | Z^n]` almost surely. -/
theorem condExp_xEmb_eq_of_isIIDSample {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝔛 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ] [MeasurableSpace 𝔛]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵)}
    {ωX : 𝒳 × ℬ → 𝔛} {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ}
    (hωX : Measurable ωX) (hβ : Measurable β_hat) (h_iid : IsIIDSample (fun i ω ↦ S ω i) ν P)
    (hν : ν ∈ CondIndepNullSet 𝒳 (EuclideanSpace ℝ (Fin K)) 𝒵)
    (hν_int : Integrable (fun v : 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵 ↦ v.2.1) ν)
    (h_beta : BetaMeanNoCondDep S β_hat P) (i : Fin n) :
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
            (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat]
      =ᵐ[P] P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω j ↦ (S ω j).2.2] ∧
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat]
      =ᵐ[P] P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω j ↦ (S ω j).2.2] := by
  have h_int : ∀ j : Fin n, Integrable (fun ω ↦ (S ω j).2.1) P := fun j ↦
    (integrable_map_measure (measurable_fst.comp measurable_snd).aestronglyMeasurable
      (h_iid.measurable j).aemeasurable).mp (h_iid.map_eq j ▸ hν_int)
  exact condExp_xEmb_eq_of_sample_ci hωX (measurable_pi_iff.mpr h_iid.measurable) hβ
    (condIndepNull_implies_isIIDSample h_iid hν) h_int h_beta i

/-- **Theorem 12 (`thm:beta-mean`, L563-600), regular conditional distribution form**: under
**Assumption 11** (`BetaMeanNoCondDep`), the text-level null `P.map S ∈ TextNullClass` with
coordinatewise integrable `Y_i` transfers to the `X`-embedded conditional mean null
`XEmbeddedMeanNull κX β_hat P` ($H_0 \implies H_0^{\omega_X,\mathrm{mean}}$). -/
theorem textNull_imp_xEmbeddedMeanNull {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝔛 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace ℬ] [MeasurableSpace 𝔛]
    [StandardBorelSpace 𝔛] [StandardBorelSpace 𝒵] {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ}
    {κX : Kernel ℬ (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝒵)} [IsMarkovKernel κX]
    (hωX : Measurable ωX) (hS : Measurable S) (hβ : Measurable β_hat)
    (hκX : HasCondDistrib (fun ω ↦ embedSampleX ωX (S ω) (β_hat ω)) β_hat κX P)
    (h_null : P.map S ∈ TextNullClass n 𝒳 (EuclideanSpace ℝ (Fin K)) 𝒵)
    (h_int : ∀ i : Fin n, Integrable (fun ω ↦ (S ω i).2.1) P)
    (h_beta : BetaMeanNoCondDep S β_hat P) : XEmbeddedMeanNull κX β_hat P := by
  rcases h_null with ⟨P0, hP0, hmap_eq⟩
  have h_samp := pi_mem_sampleCondIndepNullSet_of_mem_condIndepNullSet (n := n) hP0
  rw [← hmap_eq, mem_sampleCondIndepNullSet_iff] at h_samp
  have hCI := (subsigmaCondIndep_comap_iff_map hS measurable_projX measurable_projY
    measurable_projZ).mpr h_samp.2
  refine (disintMeanNull_sample ((measurable_embedSampleX hωX).comp (hS.prodMk hβ))
    hβ hκX h_int).mp fun i ↦ ?_
  obtain ⟨h3, h4⟩ := condExp_xEmb_eq_of_sample_ci hωX hS hβ hCI h_int h_beta i
  exact h3.trans h4.symm

end Assumption11AndTheorem12

section Assumption13AndTheorem14

/-- Branch (a) of **Assumption 1 (`ass:gamma_no_cond_dep`)**, i.e.
$\hat\gamma \perp Y^n \mid ((X^{\omega_X}, Z)^n, \hat\beta)$, together with coordinatewise
integrability implies **Assumption 13 (`ass:mean-gamma`, L617)**. -/
theorem meanGammaNoCondDep_of_gammaNoCondDep_left {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔛 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔛] {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵}
    {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hωX : Measurable ωX) (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (hCI : SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
        mℬ.comap β_hat) (m𝒞.comap γ_hat)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → EuclideanSpace ℝ (Fin K))).comap
        fun ω j ↦ (S ω j).2.1) P)
    (h_int : ∀ i : Fin n, Integrable (fun ω ↦ (S ω i).2.1) P) :
    MeanGammaNoCondDep ωX S β_hat γ_hat P := by
  intro i
  have hCond : Measurable fun ω ↦
      ((fun j ↦ ωX ((S ω j).1, β_hat ω), fun j ↦ (S ω j).2.2), β_hat ω) :=
    ((measurable_pi_iff.mpr fun j ↦
        hωX.comp ((measurable_fst.comp ((measurable_pi_apply j).comp hS)).prodMk hβ)).prodMk
      (measurable_projZ.comp hS)).prodMk hβ
  have h_comap : (inferInstance : MeasurableSpace (((Fin n → 𝔛) × (Fin n → 𝒵)) × ℬ)).comap
      (fun ω ↦ ((fun j ↦ ωX ((S ω j).1, β_hat ω), fun j ↦ (S ω j).2.2), β_hat ω)) =
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
        mℬ.comap β_hat := by
    rw [comap_prodMk_eq (fun ω ↦ (fun j ↦ ωX ((S ω j).1, β_hat ω), fun j ↦ (S ω j).2.2)) β_hat,
      comap_prodMk_eq (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) (fun ω j ↦ (S ω j).2.2)]
  have hCI' : SubsigmaCondIndep
      ((inferInstance : MeasurableSpace (((Fin n → 𝔛) × (Fin n → 𝒵)) × ℬ)).comap
        fun ω ↦ ((fun j ↦ ωX ((S ω j).1, β_hat ω), fun j ↦ (S ω j).2.2), β_hat ω))
      (m𝒞.comap γ_hat)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → EuclideanSpace ℝ (Fin K))).comap
        fun ω j ↦ (S ω j).2.1) P := by rwa [h_comap]
  have hce := condExp_comp_eq_of_condIndep hγ (measurable_projY.comp hS) hCond hCI'
    (measurable_pi_apply i).stronglyMeasurable (h_int i)
  rwa [h_comap, sup_comm, sup_assoc] at hce

/-- Whenever $\hat\gamma$ is measurable with respect to $\sigma(X^{\omega_X,n}, Z^n, \hat\beta)$,
**Assumption 13 (`ass:mean-gamma`, L608)** holds automatically. -/
theorem meanGammaNoCondDep_of_measurable_XEmb_Z {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔛 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞]
    [MeasurableSpace 𝔛] {ωX : 𝒳 × ℬ → 𝔛} {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵}
    {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞} {P : Measure Ω}
    (h_le : m𝒞.comap γ_hat ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
        mℬ.comap β_hat) : MeanGammaNoCondDep ωX S β_hat γ_hat P := fun _ ↦ by
  rw [← sup_assoc, sup_of_le_left h_le]

/-- Whenever $\hat\gamma$ is independent of $(S, \hat\beta)$ and $Y_i$ are integrable,
**Assumption 13 (`ass:mean-gamma`, L608)** holds. -/
theorem meanGammaNoCondDep_of_indep {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔛 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞]
    [MeasurableSpace 𝔛] {P : Measure Ω} [IsProbabilityMeasure P] {ωX : 𝒳 × ℬ → 𝔛}
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hωX : Measurable ωX) (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_indep : IndepFun γ_hat (fun ω ↦ (S ω, β_hat ω)) P)
    (h_int : ∀ i : Fin n, Integrable (fun ω ↦ (S ω i).2.1) P) :
    MeanGammaNoCondDep ωX S β_hat γ_hat P := by
  have hpXωZβ : Measurable (fun sb : (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵) × ℬ ↦
      ((fun j ↦ ωX ((sb.1 j).1, sb.2), fun j ↦ (sb.1 j).2.2), sb.2)) :=
    ((measurable_pi_iff.mpr fun j ↦
        hωX.comp ((measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
          measurable_snd)).prodMk (measurable_projZ.comp measurable_fst)).prodMk measurable_snd
  have h_wu := condIndep_weak_union_right (mΩ := mΩ) hγ (hS.prodMk hβ) hpXωZβ bot_le
    (subsigmaCondIndep_of_indepFun hγ (hS.prodMk hβ) h_indep)
  rw [bot_sup_eq] at h_wu
  change SubsigmaCondIndep
    ((inferInstance : MeasurableSpace (((Fin n → 𝔛) × (Fin n → 𝒵)) × ℬ)).comap
      fun ω ↦ ((fun j ↦ ωX ((S ω j).1, β_hat ω), fun j ↦ (S ω j).2.2), β_hat ω)) _ _ _ at h_wu
  rw [comap_prodMk_eq (fun ω ↦ (fun j ↦ ωX ((S ω j).1, β_hat ω), fun j ↦ (S ω j).2.2)) β_hat,
    comap_prodMk_eq (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) (fun ω j ↦ (S ω j).2.2)] at h_wu
  exact meanGammaNoCondDep_of_gammaNoCondDep_left hωX hS hβ hγ (h_wu.mono_right
    (comap_comp_le (measurable_projY.comp measurable_fst) (fun ω ↦ (S ω, β_hat ω)))) h_int

/-- Step 2 of **Theorem 14 (`thm:mean-transfer`, L650-660)**: under `MeanGammaNoCondDep` and the
`X`-embedded conditional mean equality `𝔼[Y_i | X^{ω_X,n}, Z^n, β_hat] = 𝔼[Y_i | Z^n, β_hat]`,
adjoining `γ_hat` to `(Z^n, β_hat)` leaves `m_i := 𝔼[Y_i | Z^n, β_hat]` unchanged a.s. -/
theorem condExp_Z_theta_eq_condExp_Z_beta {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔛 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔛] {P : Measure Ω} [IsFiniteMeasure P]
    {ωX : 𝒳 × ℬ → 𝔛} {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵}
    {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hωX : Measurable ωX) (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_gamma : MeanGammaNoCondDep ωX S β_hat γ_hat P)
    (h_xemb : ∀ i : Fin n,
      P[fun ω ↦ (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
              (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat] =ᵐ[P]
        P[fun ω ↦ (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat]) (i : Fin n) :
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] =ᵐ[P]
      P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat] := by
  have hmXω : ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
      fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ≤ mΩ :=
    (measurable_pi_iff.mpr fun j ↦
      hωX.comp ((measurable_fst.comp ((measurable_pi_apply j).comp hS)).prodMk hβ)).comap_le
  exact condExp_eq_of_le_eq (mΩ := mΩ) (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
    (sup_le (sup_le hmXω (measurable_projZ.comp hS).comap_le) (sup_le hβ.comap_le hγ.comap_le))
    ((h_gamma i).trans (h_xemb i))
    (stronglyMeasurable_condExp.mono (sup_le le_sup_left (le_sup_of_le_right le_sup_left)))
    integrable_condExp

/-- **Theorem 14 (`thm:mean-transfer`, L619-678), conditional-expectation core (Steps 2-3)**:
under **Assumption 13** (`MeanGammaNoCondDep`) and condition `(ii')` (`MeanSufficientZ`), the
`X`-embedded mean null equality `𝔼[Y_i | X^{ω_X,n}, Z^n, β_hat] = 𝔼[Y_i | Z^n, β_hat]` implies
that both `𝔼[Y_i | X^{ω_X,n}, Z^{ω_Z,n}, θ_hat]` and `𝔼[Y_i | Z^{ω_Z,n}, θ_hat]` equal `m_i`
a.s. -/
theorem condExp_emb_eq_of_condExp_xEmb {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {P : Measure Ω} [IsFiniteMeasure P] {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hωX : Measurable ωX) (hωZ : Measurable ωZ) (hS : Measurable S)
    (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (h_gamma : MeanGammaNoCondDep ωX S β_hat γ_hat P)
    (h_suff : MeanSufficientZ ωZ S β_hat γ_hat P)
    (h_xemb : ∀ i : Fin n,
      P[fun ω ↦ (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
              (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat] =ᵐ[P]
        P[fun ω ↦ (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat]) (i : Fin n) :
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
            (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] =ᵐ[P]
      P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat] ∧
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] =ᵐ[P]
      P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat] := by
  have hmXω : ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
      fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ≤ mΩ :=
    (measurable_pi_iff.mpr fun j ↦
      hωX.comp ((measurable_fst.comp ((measurable_pi_apply j).comp hS)).prodMk hβ)).comap_le
  have hmZn := (measurable_projZ.comp hS).comap_le
  have hmZω := comap_embed_le hωZ (fun ω j ↦ (S ω j).2.2) γ_hat
  have hm_embXZ_le :
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
          (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
        (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat) ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
          (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
        (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat) :=
    sup_le (sup_le (le_sup_of_le_left le_sup_left)
      (hmZω.trans (sup_le (le_sup_of_le_left le_sup_right)
        (le_sup_of_le_right le_sup_right)))) le_sup_right
  have hm_XZθ_le := sup_le (sup_le hmXω hmZn) (sup_le hβ.comap_le hγ.comap_le)
  have h_tower_XZ := (condExp_condExp_of_le hm_embXZ_le hm_XZθ_le).symm.trans
    (condExp_congr_ae ((h_gamma i).trans (h_xemb i)))
  have h_tower_Z := (condExp_condExp_of_le
    (sup_le (hmZω.trans (sup_le le_sup_left (le_sup_of_le_right le_sup_right))) le_sup_right)
    (sup_le hmZn (sup_le hβ.comap_le hγ.comap_le))).symm.trans
    (condExp_congr_ae (condExp_Z_theta_eq_condExp_Z_beta hωX hS hβ hγ h_gamma h_xemb i))
  have h_m_embXZ := (condExp_congr_ae (h_suff i)).trans
    ((EventuallyEq.of_eq (condExp_of_stronglyMeasurable (hm_embXZ_le.trans hm_XZθ_le)
      (stronglyMeasurable_condExp.mono (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
      integrable_condExp)).trans (h_suff i).symm)
  exact ⟨h_tower_XZ.trans h_m_embXZ, h_tower_Z.trans (h_suff i).symm⟩

/-- **Theorem 14 (`thm:mean-transfer`, L619-678), regular conditional distribution form**: under
**Assumption 13** (`MeanGammaNoCondDep`) and condition `(ii')` (`MeanSufficientZ`), the
`X`-embedded mean null `XEmbeddedMeanNull κX β_hat P` transfers to the fully embedded mean null
`EmbeddedMeanNull κ (fun ω ↦ (β_hat ω, γ_hat ω)) P`
($H_0^{\omega_X,\mathrm{mean}} \implies H_0^{\omega,\mathrm{mean}}$). -/
theorem xEmbeddedMeanNull_imp_embeddedMeanNull {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝔛] [StandardBorelSpace 𝒵] [StandardBorelSpace 𝔗]
    {P : Measure Ω} [IsFiniteMeasure P] {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    {κX : Kernel ℬ (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝒵)} [IsMarkovKernel κX]
    {κ : Kernel (ℬ × 𝒞) (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)} [IsMarkovKernel κ]
    (hωX : Measurable ωX) (hωZ : Measurable ωZ) (hS : Measurable S)
    (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (hκX : HasCondDistrib (fun ω ↦ embedSampleX ωX (S ω) (β_hat ω)) β_hat κX P)
    (hκ : HasCondDistrib (fun ω ↦ embedSample ωX ωZ (S ω) (β_hat ω) (γ_hat ω))
      (fun ω ↦ (β_hat ω, γ_hat ω)) κ P)
    (h_int : ∀ i : Fin n, Integrable (fun ω ↦ (S ω i).2.1) P)
    (h_gamma : MeanGammaNoCondDep ωX S β_hat γ_hat P)
    (h_suff : MeanSufficientZ ωZ S β_hat γ_hat P)
    (hX_null : XEmbeddedMeanNull κX β_hat P) :
    EmbeddedMeanNull κ (fun ω ↦ (β_hat ω, γ_hat ω)) P := by
  have h_xemb := (disintMeanNull_sample ((measurable_embedSampleX hωX).comp (hS.prodMk hβ))
    hβ hκX h_int).mpr hX_null
  refine (disintMeanNull_sample ((measurable_embedSample hωX hωZ).comp
    (hS.prodMk (hβ.prodMk hγ))) (hβ.prodMk hγ) hκ h_int).mp fun i ↦ ?_
  rw [comap_prodMk_eq β_hat γ_hat]
  obtain ⟨hL, hR⟩ := condExp_emb_eq_of_condExp_xEmb hωX hωZ hS hβ hγ h_gamma h_suff h_xemb i
  exact hL.trans hR.symm

/-- Tower identity of **L680**: whenever $\mathbb{E}[Y_i \mid Z^n, \hat\theta] =
\mathbb{E}[Y_i \mid Z^n, \hat\beta]$ a.s. (as in Step 2 of Theorem 14), $\mathbb{E}[Y_i \mid
Z^{\omega_Z,n}, \hat\theta] = \mathbb{E}[m_i \mid Z^{\omega_Z,n}, \hat\theta]$ a.s., where
$m_i := \mathbb{E}[Y_i \mid Z^n, \hat\beta]$. -/
theorem condExp_embZ_eq_condExp_m {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔗 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞]
    [MeasurableSpace 𝔗] {P : Measure Ω} [IsFiniteMeasure P] {ωZ : 𝒵 × 𝒞 → 𝔗}
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hωZ : Measurable ωZ) (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (hγ_Z : ∀ i : Fin n,
      P[fun ω ↦ (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] =ᵐ[P]
        P[fun ω ↦ (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat]) (i : Fin n) :
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] =ᵐ[P]
      P[P[fun ω ↦ (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat] |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] :=
  (condExp_condExp_of_le
    (sup_le ((comap_embed_le hωZ (fun ω j ↦ (S ω j).2.2) γ_hat).trans
      (sup_le le_sup_left (le_sup_of_le_right le_sup_right))) le_sup_right)
    (sup_le (measurable_projZ.comp hS).comap_le (sup_le hβ.comap_le hγ.comap_le))).symm.trans
    (condExp_congr_ae (hγ_Z i))

/-- Counterexample showing `hγ_Z` in `condExp_embZ_eq_condExp_m` and
`meanSufficientZ_iff_condExp_eq` cannot be omitted outside $H_0^{\omega_X,\mathrm{mean}}$ even
when Assumptions 11 and 13 both hold: for $X_0 = Y_0$ Rademacher, trivial $Z_0, \hat\beta$,
$\omega_X(x, b) = x$, and in-sample $\hat\gamma = X^{\omega_X}_0 = Y_0$, Assumptions 11, 13, and
`(ii')` hold ($m_0 = 0$), whereas $\mathbb{E}[Y_0 \mid Z^{\omega_Z,n}, \hat\theta] = Y_0 \neq 0
= m_0$. -/
theorem exists_condExp_embZ_ne_condExp_m :
    ∃ (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (S : Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Unit)
      (β_hat : Fin 4 → Unit) (γ_hat : Fin 4 → EuclideanSpace ℝ (Fin 1))
      (ωX : EuclideanSpace ℝ (Fin 1) × Unit → EuclideanSpace ℝ (Fin 1))
      (ωZ : Unit × EuclideanSpace ℝ (Fin 1) → Unit),
      Measurable ωX ∧ Measurable ωZ ∧ Measurable S ∧ Measurable β_hat ∧ Measurable γ_hat ∧
      (∀ i : Fin 1, Integrable (fun ω ↦ (S ω i).2.1) P) ∧
      BetaMeanNoCondDep S β_hat P ∧ MeanGammaNoCondDep ωX S β_hat γ_hat P ∧
      MeanSufficientZ ωZ S β_hat γ_hat P ∧
      ¬ (P[fun ω ↦ (S ω 0).2.1 |
            (MeasurableSpace.pi : MeasurableSpace (Fin 1 → Unit)).comap
                (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
              ((inferInstance : MeasurableSpace Unit).comap β_hat ⊔
                (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 1))).comap γ_hat)] =ᵐ[P]
          P[P[fun ω ↦ (S ω 0).2.1 |
              (MeasurableSpace.pi : MeasurableSpace (Fin 1 → Unit)).comap
                  (fun ω j ↦ (S ω j).2.2) ⊔
                (inferInstance : MeasurableSpace Unit).comap β_hat] |
            (MeasurableSpace.pi : MeasurableSpace (Fin 1 → Unit)).comap
                (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
              ((inferInstance : MeasurableSpace Unit).comap β_hat ⊔
                (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 1))).comap γ_hat)]) := by
  let e1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ r
  let Y₀ : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k.val < 2 then e1 1 else e1 (-1)
  let S : Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × Unit :=
    fun k _ ↦ (Y₀ k, Y₀ k, ())
  have : IsProbabilityMeasure unifFour := isProb_unifFour
  have hm0_eq : unifFour[fun ω ↦ (S ω 0).2.1 |
      (MeasurableSpace.pi : MeasurableSpace (Fin 1 → Unit)).comap (fun ω j ↦ (S ω j).2.2) ⊔
        (inferInstance : MeasurableSpace Unit).comap (fun _ : Fin 4 ↦ ())] = 0 := by
    rw [sup_eq_bot_iff.mpr ⟨comap_subsing_bot _, comap_subsing_bot _⟩, condExp_bot]
    have h0 : ∫ ω, (S ω 0).2.1 ∂unifFour = 0 := by
      rw [integral_unifFour, Fin.sum_univ_four]; ext j; simp [S, Y₀, e1]
    ext ω; simp [h0]
  have hβ_mean : BetaMeanNoCondDep S (fun _ ↦ ()) unifFour :=
    betaMeanNoCondDep_of_measurable_XZ ((comap_subsing_bot _).trans_le bot_le)
  have hγ_le : (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 1))).comap Y₀ ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin 1 → EuclideanSpace ℝ (Fin 1))).comap
        (fun ω j ↦ (Prod.fst : EuclideanSpace ℝ (Fin 1) × Unit → _) ((S ω j).1, ())) :=
    comap_comp_le (measurable_pi_apply 0) (fun ω _ ↦ Y₀ ω)
  have hγ_mean : MeanGammaNoCondDep Prod.fst S (fun _ ↦ ()) Y₀ unifFour :=
    meanGammaNoCondDep_of_measurable_XEmb_Z (hγ_le.trans (le_sup_of_le_left le_sup_left))
  refine ⟨unifFour, inferInstance, S, fun _ ↦ (), Y₀, Prod.fst, fun _ ↦ (), measurable_fst,
    measurable_const, measurable_of_countable _, measurable_const, measurable_of_countable _,
    fun _ ↦ Integrable.of_finite, hβ_mean, hγ_mean, fun i ↦ by
      fin_cases i; change unifFour[fun ω ↦ (S ω 0).2.1 | _] =ᵐ[unifFour]
        unifFour[unifFour[fun ω ↦ (S ω 0).2.1 | _] | _]; rw [hm0_eq, condExp_zero], ?_⟩
  have hY_sm : StronglyMeasurable[(MeasurableSpace.pi : MeasurableSpace (Fin 1 → Unit)).comap
      (fun ω j ↦ ()) ⊔ ((inferInstance : MeasurableSpace Unit).comap (fun _ : Fin 4 ↦ ()) ⊔
        (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 1))).comap Y₀)]
      (fun ω ↦ (S ω 0).2.1) :=
    (stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)).mono
      (le_sup_of_le_right le_sup_right)
  rw [hm0_eq, condExp_zero, condExp_of_stronglyMeasurable
    (sup_le (measurable_of_countable _).comap_le
      (sup_le measurable_const.comap_le (measurable_of_countable _).comap_le))
    hY_sm Integrable.of_finite]
  intro h_ae
  have h0_mem : Y₀ 0 = 0 := by
    by_contra hne
    have h_le : unifFour {0} ≤ unifFour {k : Fin 4 | Y₀ k ≠ 0} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [show unifFour {k : Fin 4 | Y₀ k ≠ 0} = 0 from h_ae, unifFour_sing] at h_le
    norm_num at h_le
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0_mem; norm_num [Y₀, e1] at this

/-- **Regression coincidence characterization of `(ii')` (L680)**: whenever
$\mathbb{E}[Y_i \mid Z^n, \hat\theta] = \mathbb{E}[Y_i \mid Z^n, \hat\beta]$ a.s. for all $i$,
`MeanSufficientZ` holds if and only if the embedded regression
$\mathbb{E}[Y_i \mid Z^{\omega_Z,n}, \hat\theta]$ coincides a.s. with
$m_i = \mathbb{E}[Y_i \mid Z^n, \hat\beta]$ for all $i$. -/
theorem meanSufficientZ_iff_condExp_eq {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔗 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞]
    [MeasurableSpace 𝔗] {P : Measure Ω} [IsFiniteMeasure P] {ωZ : 𝒵 × 𝒞 → 𝔗}
    {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵} {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hωZ : Measurable ωZ) (hS : Measurable S) (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    (hγ_Z : ∀ i : Fin n,
      P[fun ω ↦ (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] =ᵐ[P]
        P[fun ω ↦ (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat]) :
    MeanSufficientZ ωZ S β_hat γ_hat P ↔
      ∀ i : Fin n,
        P[fun ω ↦ (S ω i).2.1 |
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
              mℬ.comap β_hat] =ᵐ[P]
          P[fun ω ↦ (S ω i).2.1 |
            (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
                (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
              (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] := by
  refine forall_congr' fun i ↦ ?_
  have h_id := condExp_embZ_eq_condExp_m hωZ hS hβ hγ hγ_Z i
  exact ⟨fun h ↦ h.trans h_id.symm, fun h ↦ h.trans h_id⟩

/-- **Sufficient-statistic factorization criterion for `MeanSufficientZ` (L684)**: if for each
$i \in \mathrm{Fin}\;n$, $m_i = g_i(t_i(Z_i))$ a.s. for a measurable space $\mathcal{T}_i$, a map
$t_i : \mathcal{Z} \to \mathcal{T}_i$, and a strongly measurable function $g_i : \mathcal{T}_i \to
\mathbb{R}^K$ such that $t_i(Z_i)$ is $\sigma(Z^{\omega_Z,n}, \hat\theta)$-measurable, then
`MeanSufficientZ` holds. -/
theorem meanSufficientZ_of_factor_through {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔗 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔗]
    {𝒯 : Fin n → Type*} [m𝒯 : ∀ i, MeasurableSpace (𝒯 i)] {P : Measure Ω} [IsFiniteMeasure P]
    {ωZ : 𝒵 × 𝒞 → 𝔗} {S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵}
    {β_hat : Ω → ℬ} {γ_hat : Ω → 𝒞}
    (hωZ : Measurable ωZ) (hZ : ∀ j : Fin n, Measurable fun ω ↦ (S ω j).2.2)
    (hβ : Measurable β_hat) (hγ : Measurable γ_hat)
    {t : ∀ i : Fin n, 𝒵 → 𝒯 i} {g : ∀ i : Fin n, 𝒯 i → EuclideanSpace ℝ (Fin K)}
    (hg : ∀ i : Fin n, StronglyMeasurable (g i))
    (hm_eq : ∀ i : Fin n,
      P[fun ω ↦ (S ω i).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
            mℬ.comap β_hat] =ᵐ[P] fun ω ↦ g i (t i (S ω i).2.2))
    (ht_le : ∀ i : Fin n,
      (m𝒯 i).comap (fun ω ↦ t i (S ω i).2.2) ≤
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)) : MeanSufficientZ ωZ S β_hat γ_hat P := fun i ↦ by
  have hm_embZ_le :
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
          (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
        (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat) ≤ mΩ :=
    sup_le ((measurable_pi_iff.mpr fun j ↦ hωZ.comp ((hZ j).prodMk hγ)).comap_le)
      (sup_le hβ.comap_le hγ.comap_le)
  have hgt_sm : StronglyMeasurable[
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
          (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
        (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)] (fun ω ↦ g i (t i (S ω i).2.2)) :=
    ((hg i).comp_measurable (Measurable.of_comap_le le_rfl)).mono (ht_le i)
  have h_ce_gt := condExp_of_stronglyMeasurable hm_embZ_le hgt_sm
    (integrable_condExp.congr (hm_eq i))
  exact (hm_eq i).trans
    ((EventuallyEq.of_eq h_ce_gt.symm).trans (condExp_congr_ae (hm_eq i)).symm)

end Assumption13AndTheorem14

section MeanECITValidityAndAsymptotics

/-- **Mean eCIT finite-sample validity (L697)**: if a measurable CIT $\psi$ is valid at level
$\alpha$ for `EmbeddedMeanNullClass`, then the induced eCIT $\varphi_\omega$ is valid at level
$\alpha$ for `MeanSufficientNullClass`. -/
theorem isValidECIT_of_isValidCIT_mean {n K : ℕ} {𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace ℬ] [MeasurableSpace 𝒞]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝒵] [StandardBorelSpace 𝔛] [StandardBorelSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {ψ : (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗) × ℝ → Bool} (hψ : Measurable ψ)
    {estKernel : Kernel (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵) (ℬ × 𝒞)}
    [IsMarkovKernel estKernel] {α : ℝ}
    (h_valid : IsValidCIT ψ (EmbeddedMeanNullClass n K 𝔛 𝔗) α) :
    IsValidECIT ωX ωZ ψ estKernel (MeanSufficientNullClass n K ωX ωZ estKernel) α := by
  rintro PS ⟨hPS_null, hPS_int, h_beta, h_gamma, h_suff⟩
  have : IsProbabilityMeasure PS := isProb_of_textNull hPS_null
  let Pjoint := PS ⊗ₘ estKernel
  obtain ⟨p₀⟩ := nonempty_of_prob Pjoint
  have : Nonempty (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝒵) := ⟨embedSampleX ωX p₀.1 p₀.2.1⟩
  have : Nonempty (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗) :=
    ⟨embedSample ωX ωZ p₀.1 p₀.2.1 p₀.2.2⟩
  have hκX := hasCondDistrib_condDistrib (P := Pjoint)
    ((measurable_embedSampleX hωX).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_fst.comp measurable_snd)
  have hκ := hasCondDistrib_condDistrib (P := Pjoint)
    ((measurable_embedSample hωX hωZ).comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))
    measurable_snd
  have hPjoint_int := integrable_fst_compProd (κ := estKernel) hPS_int
  have h_fst_eq : Pjoint.map Prod.fst = PS := Measure.fst_compProd PS estKernel
  have hX_null := textNull_imp_xEmbeddedMeanNull hωX measurable_fst
    (measurable_fst.comp measurable_snd) hκX (h_fst_eq.symm ▸ hPS_null) hPjoint_int h_beta
  exact ecitRejectProb_le_of_ae_mem hωX hωZ hψ hκ h_valid
    (xEmbeddedMeanNull_imp_embeddedMeanNull hωX hωZ measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
      hκX hκ hPjoint_int h_gamma h_suff hX_null)

private lemma measurable_indepEmbedMap {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ) :
    Measurable fun q : (ℬ × 𝒞) × (Fin n → 𝒳 × 𝒴 × 𝒵) ↦ embedSample ωX ωZ q.2 q.1.1 q.1.2 :=
  (measurable_embedSample hωX hωZ).comp (measurable_snd.prodMk
    ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))

private noncomputable def indepEmbedKernel {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗) (PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)) :
    Kernel (ℬ × 𝒞) (Fin n → 𝔛 × 𝒴 × 𝔗) :=
  (Kernel.id ×ₖ Kernel.const (ℬ × 𝒞) PS).map fun q ↦ embedSample ωX ωZ q.2 q.1.1 q.1.2

private lemma indepEmbedKernel_apply {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    (PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)) [IsProbabilityMeasure PS] (θ : ℬ × 𝒞) :
    indepEmbedKernel ωX ωZ PS θ = PS.map (fun s ↦ embedSample ωX ωZ s θ.1 θ.2) := by
  have hΦ := measurable_indepEmbedMap (n := n) (𝒴 := 𝒴) hωX hωZ
  rw [indepEmbedKernel, Kernel.map_apply _ hΦ, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply]
  have h_dirac_prod : (Measure.dirac θ).prod PS = PS.map (Prod.mk θ) := by
    ext E hE; rw [Measure.prod_apply hE, lintegral_dirac' _ (measurable_measure_prodMk_left hE),
      Measure.map_apply (measurable_prodMk_left : Measurable (Prod.mk θ)) hE]
  rw [h_dirac_prod, Measure.map_map hΦ (measurable_prodMk_left : Measurable (Prod.mk θ))]; rfl

private lemma hasCondDistrib_indepEmbedKernel {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)} [IsProbabilityMeasure PS]
    {estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)} [IsMarkovKernel estKernel]
    (h_indep : IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel)) :
    HasCondDistrib (fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦ embedSample ωX ωZ p.1 p.2.1 p.2.2)
      Prod.snd (indepEmbedKernel ωX ωZ PS) (PS ⊗ₘ estKernel) := by
  let Pjoint := PS ⊗ₘ estKernel
  have hΦ := measurable_indepEmbedMap (n := n) (𝒴 := 𝒴) hωX hωZ
  have : IsMarkovKernel (indepEmbedKernel ωX ωZ PS) := Kernel.IsMarkovKernel.map _ hΦ
  refine ⟨(measurable_snd.prodMk
    (hΦ.comp (measurable_snd.prodMk measurable_fst))).aemeasurable, ?_⟩
  have h_swap : Pjoint.map (fun p ↦ (p.2, p.1)) = (Pjoint.map Prod.snd).prod PS := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable).mp h_indep]
    congr 1; exact Measure.fst_compProd PS estKernel
  have h_lhs : Pjoint.map (fun p ↦ (p.2, embedSample ωX ωZ p.1 p.2.1 p.2.2)) =
      ((Pjoint.map Prod.snd).prod PS).map
        (fun q ↦ (q.1, embedSample ωX ωZ q.2 q.1.1 q.1.2)) := by
    rw [← h_swap,
      Measure.map_map (measurable_fst.prodMk hΦ) (measurable_snd.prodMk measurable_fst)]
    rfl
  rw [h_lhs]; ext A hA
  rw [Measure.map_apply (measurable_fst.prodMk hΦ) hA,
    Measure.prod_apply ((measurable_fst.prodMk hΦ) hA), Measure.compProd_apply hA]
  refine lintegral_congr fun θ ↦ ?_
  have hΦθ : Measurable fun s : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ embedSample ωX ωZ s θ.1 θ.2 :=
    hΦ.comp measurable_prodMk_left
  rw [indepEmbedKernel_apply hωX hωZ PS θ, Measure.map_apply hΦθ (measurable_prodMk_left hA)]; rfl

private lemma ae_indepEmbedKernel_mem_productNull {n K : ℕ} [NeZero n] {𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace ℬ] [MeasurableSpace 𝒞]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝒵] [StandardBorelSpace 𝔛] [StandardBorelSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {estKernel : Kernel (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵) (ℬ × 𝒞)}
    [IsMarkovKernel estKernel] {PS : Measure (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵)}
    (hPS : PS ∈ MeanSufficientNullClass n K ωX ωZ estKernel)
    (h_indep : IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel)) :
    ∀ᵐ θ ∂((PS ⊗ₘ estKernel).map Prod.snd),
      indepEmbedKernel ωX ωZ PS θ ∈ EmbeddedMeanProductNullClass n K 𝔛 𝔗 := by
  rcases hPS with ⟨⟨P0, hP0, hPS_eq⟩, hPS_int, h_beta, h_gamma, h_suff⟩
  have : IsProbabilityMeasure P0 := (mem_condIndepNullSet_iff.mp hP0).1
  have : IsProbabilityMeasure PS := hPS_eq ▸ inferInstance
  let Pjoint := PS ⊗ₘ estKernel
  obtain ⟨p₀⟩ := nonempty_of_prob Pjoint
  have : Nonempty (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝒵) := ⟨embedSampleX ωX p₀.1 p₀.2.1⟩
  have hκX := hasCondDistrib_condDistrib (P := Pjoint)
    ((measurable_embedSampleX hωX).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_fst.comp measurable_snd)
  have : IsMarkovKernel (indepEmbedKernel ωX ωZ PS) :=
    Kernel.IsMarkovKernel.map _ (measurable_indepEmbedMap hωX hωZ)
  have hPjoint_int := integrable_fst_compProd (κ := estKernel) hPS_int
  have h_fst_eq : Pjoint.map Prod.fst = PS := Measure.fst_compProd PS estKernel
  have hX_null := textNull_imp_xEmbeddedMeanNull hωX measurable_fst
    (measurable_fst.comp measurable_snd) hκX (h_fst_eq.symm ▸ ⟨P0, hP0, hPS_eq⟩)
    hPjoint_int h_beta
  have h_emb_null := xEmbeddedMeanNull_imp_embeddedMeanNull hωX hωZ measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    hκX (hasCondDistrib_indepEmbedKernel hωX hωZ h_indep) hPjoint_int h_gamma h_suff hX_null
  have hP0_int : Integrable (fun v : 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵 ↦ v.2.1) P0 := by
    rw [← (isIIDSample_eval_pi (n := n) P0).map_eq 0, ← hPS_eq]
    exact (integrable_map_measure (measurable_fst.comp measurable_snd).aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mpr (hPS_int 0)
  filter_upwards [h_emb_null] with θ hθ_samp
  let φθ : 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵 → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 :=
    fun v ↦ (ωX (v.1, θ.1), v.2.1, ωZ (v.2.2, θ.2))
  have hφθ : Measurable φθ := (hωX.comp (measurable_fst.prodMk measurable_const)).prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (hωZ.comp ((measurable_snd.comp measurable_snd).prodMk measurable_const)))
  have : IsProbabilityMeasure (P0.map φθ) :=
    (Measure.isProbabilityMeasure_map_iff hφθ.aemeasurable).mpr inferInstance
  have hMθ_int : Integrable (fun u : 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗 ↦ u.2.1) (P0.map φθ) :=
    (integrable_map_measure (measurable_fst.comp measurable_snd).aestronglyMeasurable
      hφθ.aemeasurable).mpr hP0_int
  have hκ_eq_pi : indepEmbedKernel ωX ωZ PS θ = Measure.pi fun _ : Fin n ↦ P0.map φθ := by
    rw [indepEmbedKernel_apply hωX hωZ PS θ, hPS_eq]
    exact Measure.pi_map_pi fun _ ↦ hφθ.aemeasurable
  rw [hκ_eq_pi] at hθ_samp ⊢
  exact ⟨P0.map φθ, (pi_mem_condExpMeanSampleNullSet_iff hMθ_int).mp hθ_samp, rfl⟩

/-- **Corollary 15 (`cor:mean-iid`, L700-726)**: for `n ≥ 1` (`[NeZero n]`), if a measurable CIT
$\psi$ is valid at level $\alpha$ for `EmbeddedMeanProductNullClass`, then $\varphi_\omega$ is
valid at level $\alpha$ for all `PS ∈ MeanSufficientNullClass` with $\hat\theta \perp S$. -/
theorem isValidECIT_of_isValidCIT_mean_product {n K : ℕ} [NeZero n] {𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace ℬ] [MeasurableSpace 𝒞]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝒵] [StandardBorelSpace 𝔛] [StandardBorelSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {ψ : (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗) × ℝ → Bool} (hψ : Measurable ψ)
    {estKernel : Kernel (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵) (ℬ × 𝒞)}
    [IsMarkovKernel estKernel] {α : ℝ}
    (h_valid : IsValidCIT ψ (EmbeddedMeanProductNullClass n K 𝔛 𝔗) α) :
    IsValidECIT ωX ωZ ψ estKernel
      {PS ∈ MeanSufficientNullClass n K ωX ωZ estKernel |
        IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel)} α := by
  rintro PS ⟨hPS, h_indep⟩
  have : IsProbabilityMeasure PS := isProb_of_textNull hPS.1
  have : IsMarkovKernel (indepEmbedKernel ωX ωZ PS) :=
    Kernel.IsMarkovKernel.map _ (measurable_indepEmbedMap hωX hωZ)
  exact ecitRejectProb_le_of_ae_mem hωX hωZ hψ
    (hasCondDistrib_indepEmbedKernel hωX hωZ h_indep) h_valid
    (ae_indepEmbedKernel_mem_productNull hωX hωZ hPS h_indep)

/-- **Intended-domain joint non-vacuity** for `MeanSufficientNullClass`,
`isValidECIT_of_isValidCIT_mean`, and **Corollary 15** (`isValidECIT_of_isValidCIT_mean_product`):
for every `n ≥ 1` and `α ∈ Set.Ioo 0 1`, on continuous `ℝ`-valued spaces with shift embeddings
`ωX(x, b) = x + b`, `ωZ(z, c) = z + c`, independent uniform `(β_hat, γ_hat)`, non-constant
continuous `(X, Y, Z)` (`X, Z ~ Unif[0, 1]` independent, `Y = e1 Z`), and exact level-`α`
randomized test `ψ(s, u) = decide (u ≤ α)`, the independent-estimator subclass of
`MeanSufficientNullClass` is nonempty and `ψ` is valid at level `α`. -/
theorem exists_nonempty_meanSufficientNullClass_indep (n : ℕ) [NeZero n] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (ωX ωZ : ℝ × ℝ → ℝ)
      (estKernel : Kernel (Fin n → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (ℝ × ℝ))
      (_ : IsMarkovKernel estKernel)
      (ψ : (Fin n → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ → Bool)
      (PS : Measure (Fin n → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)),
      Measurable ωX ∧ Measurable ωZ ∧ Measurable ψ ∧
      ωX (1, 0) ≠ ωX (0, 0) ∧ ωZ (1, 0) ≠ ωZ (0, 0) ∧
      PS ∈ MeanSufficientNullClass n 1 ωX ωZ estKernel ∧
      IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel) ∧
      IsValidCIT ψ (EmbeddedMeanNullClass n 1 ℝ ℝ) α ∧
      ecitRejectProb ωX ωZ ψ estKernel PS ≤ α := by
  let Sample := Fin n → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ
  let T := Sample × ℝ × ℝ
  let e1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ r
  have he1 : Measurable e1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  let ωX : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  let ωZ : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  let estKernel : Kernel Sample (ℝ × ℝ) := Kernel.const _
    ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1))
  let ψ : Sample × ℝ → Bool := fun p ↦ decide (p.2 ≤ α)
  have hψ : Measurable ψ := (measurable_decide_le α).comp measurable_snd
  let φ0 : ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := fun u ↦ (u.1, e1 u.2, u.2)
  have hφ0 : Measurable φ0 :=
    measurable_fst.prodMk ((he1.comp measurable_snd).prodMk measurable_snd)
  let P0 : Measure (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :=
    ((TauCeti.Probability.uniformMeasure 0 1).prod
      (TauCeti.Probability.uniformMeasure 0 1)).map φ0
  have : IsProbabilityMeasure P0 :=
    (Measure.isProbabilityMeasure_map_iff hφ0.aemeasurable).mpr inferInstance
  have hP0_null : P0 ∈ CondIndepNullSet ℝ (EuclideanSpace ℝ (Fin 1)) ℝ :=
    mem_condIndepNullSet_iff.mpr ⟨inferInstance, (subsigmaCondIndep_comap_iff_map hφ0
      measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).mp
      (condIndep_of_measurable_right (μ := (TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1))
        measurable_fst measurable_snd.comap_le (he1.comp (Measurable.of_comap_le le_rfl)))⟩
  let PS : Measure Sample := Measure.pi fun _ : Fin n ↦ P0
  have hP0_int : Integrable (fun v : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ ↦ v.2.1) P0 := by
    refine (integrable_map_measure (measurable_fst.comp measurable_snd).aestronglyMeasurable
      hφ0.aemeasurable).mpr (Integrable.mono' (integrable_const (1 : ℝ))
      (he1.comp measurable_snd).aestronglyMeasurable ?_)
    filter_upwards [(Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).mpr
      (Eventually.of_forall fun _ ↦ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)] with u hu
    change ‖e1 u.2‖ ≤ 1
    rw [show ‖e1 u.2‖ = |u.2| by simp [e1, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs],
      abs_of_pos hu.1]; exact hu.2
  have hPS_int : ∀ i : Fin n, Integrable (fun s : Sample ↦ (s i).2.1) PS := fun i ↦
    (integrable_map_measure (measurable_fst.comp measurable_snd).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp
      (((isIIDSample_eval_pi (n := n) P0).map_eq i).symm ▸ hP0_int)
  let Pjoint : Measure T := PS ⊗ₘ estKernel
  have hPjoint_eq : Pjoint = PS.prod ((TauCeti.Probability.uniformMeasure 0 1).prod
      (TauCeti.Probability.uniformMeasure 0 1)) := Measure.compProd_const
  have hPjoint_int := integrable_fst_compProd (κ := estKernel) hPS_int
  have h_ind_θS : IndepFun Prod.snd Prod.fst Pjoint :=
    hPjoint_eq ▸ (indepFun_prod measurable_id measurable_id).symm
  have h_beta : BetaMeanNoCondDep Prod.fst (fun p : T ↦ p.2.1) Pjoint :=
    betaMeanNoCondDep_of_indep measurable_fst (measurable_fst.comp measurable_snd)
      (h_ind_θS.comp measurable_fst measurable_id) hPjoint_int
  have h_gamma :
      MeanGammaNoCondDep ωX Prod.fst (fun p : T ↦ p.2.1) (fun p : T ↦ p.2.2) Pjoint := by
    refine meanGammaNoCondDep_of_indep measurable_add measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) ?_ hPjoint_int
    have h_m1 : Measurable fun p : T ↦ p.2.2 := measurable_snd.comp measurable_snd
    have h_m2 : Measurable fun p : T ↦ (p.1, p.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [hPjoint_eq, indepFun_iff_map_prod_eq_prod_map_map h_m1.aemeasurable h_m2.aemeasurable,
      ← Measure.prodAssoc_prod, Measure.map_map (h_m1.prodMk h_m2)
        MeasurableEquiv.prodAssoc.measurable,
      Measure.map_map h_m1 MeasurableEquiv.prodAssoc.measurable,
      Measure.map_map h_m2 MeasurableEquiv.prodAssoc.measurable]
    exact (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable).mp ((indepFun_prod measurable_id measurable_id).symm)
  have h_suff : MeanSufficientZ ωZ Prod.fst (fun p : T ↦ p.2.1) (fun p : T ↦ p.2.2) Pjoint := by
    refine meanSufficientZ_of_factor_through (𝒯 := fun _ ↦ ℝ) measurable_add
      (fun j ↦ (measurable_snd.comp measurable_snd).comp
        ((measurable_pi_apply j).comp measurable_fst))
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
      (fun _ ↦ he1.stronglyMeasurable) (t := fun _ z ↦ z) (g := fun _ z ↦ e1 z)
      (fun i ↦ ?_) (fun i ↦ ?_)
    · have h_eq_set : MeasurableSet {v : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ | v.2.1 = e1 v.2.2} :=
        measurableSet_eq_fun (measurable_fst.comp measurable_snd)
          (he1.comp (measurable_snd.comp measurable_snd))
      have h_coord : ∀ᵐ v ∂P0, v.2.1 = e1 v.2.2 :=
        (ae_map_iff hφ0.aemeasurable h_eq_set).mpr (Eventually.of_forall fun _ ↦ rfl)
      have h_joint_i : Pjoint.map (fun p : T ↦ p.1 i) = P0 := by
        change Pjoint.map ((fun s : Sample ↦ s i) ∘ Prod.fst) = P0
        rw [← Measure.map_map (measurable_pi_apply i) measurable_fst]
        change Pjoint.fst.map (fun s ↦ s i) = P0
        rw [Measure.fst_compProd, (isIIDSample_eval_pi (n := n) P0).map_eq i]
      have h_ae_eq : (fun p : T ↦ (p.1 i).2.1) =ᵐ[Pjoint] fun p : T ↦ e1 (p.1 i).2.2 :=
        (ae_map_iff (f := fun p : T ↦ p.1 i)
          ((measurable_pi_apply i).comp measurable_fst).aemeasurable h_eq_set).mp
          (h_joint_i.symm ▸ h_coord)
      have hm_Zβ_le := sup_le ((measurable_projZ.comp (measurable_fst : Measurable (Prod.fst :
          T → Sample))).comap_le) (measurable_fst.comp (measurable_snd : Measurable (Prod.snd :
          T → ℝ × ℝ))).comap_le
      have h_sm := (he1.stronglyMeasurable.comp_measurable
        (measurable_pi_eval_comap (fun p : T ↦ fun j ↦ (p.1 j).2.2) i)).mono
        (le_sup_left : _ ≤ _ ⊔ (inferInstance : MeasurableSpace ℝ).comap (fun p : T ↦ p.2.1))
      exact (condExp_congr_ae h_ae_eq).trans (EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable hm_Zβ_le h_sm ((hPjoint_int i).congr h_ae_eq)))
    · rw [show (fun p : T ↦ (p.1 i).2.2) = fun p : T ↦ ωZ ((p.1 i).2.2, p.2.2) - p.2.2 by
        ext p; simp [ωZ]]
      let mSub : MeasurableSpace T :=
        (MeasurableSpace.pi : MeasurableSpace (Fin n → ℝ)).comap
            (fun p : T ↦ fun j ↦ ωZ ((p.1 j).2.2, p.2.2)) ⊔
          ((inferInstance : MeasurableSpace ℝ).comap (fun p : T ↦ p.2.1) ⊔
            (inferInstance : MeasurableSpace ℝ).comap (fun p : T ↦ p.2.2))
      have hZω_m : Measurable[mSub] (fun p : T ↦ ωZ ((p.1 i).2.2, p.2.2)) :=
        (measurable_pi_eval_comap (fun p : T ↦ fun j ↦ ωZ ((p.1 j).2.2, p.2.2)) i).mono
          le_sup_left le_rfl
      have hγ_m : Measurable[mSub] (fun p : T ↦ p.2.2) :=
        Measurable.of_comap_le (le_sup_of_le_right le_sup_right)
      exact (hZω_m.sub hγ_m).comap_le
  have hPS_mem : PS ∈ MeanSufficientNullClass n 1 ωX ωZ estKernel :=
    ⟨⟨P0, hP0_null, rfl⟩, hPS_int, h_beta, h_gamma, h_suff⟩
  have hψ_valid : IsValidCIT ψ (EmbeddedMeanNullClass n 1 ℝ ℝ) α := fun Q hQ ↦ by
    have : IsProbabilityMeasure Q := (mem_condExpMeanSampleNullSet_iff.mp hQ).1
    change (Q.prod (TauCeti.Probability.uniformMeasure 0 1)).real (ψ ⁻¹' {true}) ≤ α
    rw [measureReal_def, Measure.prod_apply (hψ (measurableSet_singleton true))]
    have h_slice : ∀ s : Sample,
        (TauCeti.Probability.uniformMeasure 0 1) (Prod.mk s ⁻¹' (ψ ⁻¹' {true})) =
          ENNReal.ofReal α := fun s ↦ by
      have h_eq : Prod.mk s ⁻¹' (ψ ⁻¹' {true}) = {u : ℝ | u ≤ α} := by
        ext u; simp [ψ]
      rw [h_eq, uniformMeasure_zero_one_Iic hα.2.le]
    simp_rw [h_slice]; rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal hα.1.le]
  refine ⟨ωX, ωZ, estKernel, inferInstance, ψ, PS, measurable_add, measurable_add, hψ,
    by norm_num [ωX], by norm_num [ωZ], hPS_mem, h_ind_θS, hψ_valid, ?_⟩
  exact isValidECIT_of_isValidCIT_mean_product measurable_add measurable_add hψ
    (fun Q hQ ↦ hψ_valid Q (embeddedMeanProductNullClass_subset_embeddedMeanNullClass n 1 ℝ ℝ hQ))
    PS ⟨hPS_mem, h_ind_θS⟩

private lemma citRejectProb_le_one_of_mem_product {n K : ℕ} {𝔛 𝔗 : Type*} [MeasurableSpace 𝔛]
    [MeasurableSpace 𝔗] {ψ : (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗) × ℝ → Bool}
    {r : ℝ} (hr : r ∈ citRejectProb ψ '' EmbeddedMeanProductNullClass n K 𝔛 𝔗) : r ≤ 1 := by
  rcases hr with ⟨_, ⟨M, hM, rfl⟩, rfl⟩
  have : IsProbabilityMeasure M := (mem_condExpMeanNullSet_iff.mp hM).1; exact measureReal_le_one

/-- **Finite-`n` supremum domination for Corollary 15 (L741-743)**: for any `n ≥ 1`, whenever the
independent-estimator subclass `P_indep` of `MeanSufficientNullClass` is nonempty, the worst-case
rejection probability of $\varphi_\omega$ over `P_indep` is bounded above by that of $\psi$ over
`EmbeddedMeanProductNullClass`. -/
theorem sSup_ecitRejectProb_le_sSup_citRejectProb_mean_product {n K : ℕ} [NeZero n]
    {𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace ℬ]
    [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    [StandardBorelSpace 𝒵] [StandardBorelSpace 𝔛] [StandardBorelSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗} (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {ψ : (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗) × ℝ → Bool} (hψ : Measurable ψ)
    {estKernel : Kernel (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵) (ℬ × 𝒞)}
    [IsMarkovKernel estKernel]
    (h_ne : {PS ∈ MeanSufficientNullClass n K ωX ωZ estKernel |
      IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel)}.Nonempty) :
    sSup (ecitRejectProb ωX ωZ ψ estKernel ''
        {PS ∈ MeanSufficientNullClass n K ωX ωZ estKernel |
          IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel)}) ≤
      sSup (citRejectProb ψ '' EmbeddedMeanProductNullClass n K 𝔛 𝔗) := by
  refine csSup_le (h_ne.image _) ?_; rintro _ ⟨PS, hPS, rfl⟩
  exact isValidECIT_of_isValidCIT_mean_product hωX hωZ hψ
    (fun Q hQ ↦ le_csSup ⟨1, fun _ ↦ citRejectProb_le_one_of_mem_product⟩ ⟨Q, hQ, rfl⟩) PS hPS

/-- **Uniform asymptotic validity transfer (L741-743)**: if a sequence of CITs $\psi_k$ is
asymptotically uniformly valid at level $\alpha$ over `EmbeddedMeanProductNullClass`,
$$\limsup_{k \to \infty} \sup_{Q \in \mathcal{P}_0^{\omega,\mathrm{mean},\otimes}} Q(\psi_k = 1)
\le \alpha,$$
then the induced eCIT sequence $\varphi_{\omega, k}$ is asymptotically uniformly valid at level
$\alpha$ over the independent-estimator subclass of `MeanSufficientNullClass`. -/
theorem limsup_sSup_ecitRejectProb_le_of_uniform_asymptotic {K : ℕ} {n : ℕ → ℕ}
    [∀ k, NeZero (n k)] {𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : ℕ → Type*}
    [∀ k, MeasurableSpace (𝒳 k)] [∀ k, MeasurableSpace (𝒵 k)] [∀ k, MeasurableSpace (ℬ k)]
    [∀ k, MeasurableSpace (𝒞 k)] [∀ k, MeasurableSpace (𝔛 k)] [∀ k, MeasurableSpace (𝔗 k)]
    [∀ k, StandardBorelSpace (𝒵 k)] [∀ k, StandardBorelSpace (𝔛 k)]
    [∀ k, StandardBorelSpace (𝔗 k)]
    {ωX : ∀ k, 𝒳 k × ℬ k → 𝔛 k} {ωZ : ∀ k, 𝒵 k × 𝒞 k → 𝔗 k}
    (hωX : ∀ k, Measurable (ωX k)) (hωZ : ∀ k, Measurable (ωZ k))
    {ψ : ∀ k, (Fin (n k) → 𝔛 k × EuclideanSpace ℝ (Fin K) × 𝔗 k) × ℝ → Bool}
    (hψ : ∀ k, Measurable (ψ k))
    {estKernel : ∀ k, Kernel (Fin (n k) → 𝒳 k × EuclideanSpace ℝ (Fin K) × 𝒵 k) (ℬ k × 𝒞 k)}
    [∀ k, IsMarkovKernel (estKernel k)]
    (h_ne : ∀ᶠ k in atTop, {PS ∈ MeanSufficientNullClass (n k) K (ωX k) (ωZ k) (estKernel k) |
      IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel k)}.Nonempty) {α : ℝ}
    (h_asymp : Filter.limsup
      (fun k ↦ sSup (citRejectProb (ψ k) '' EmbeddedMeanProductNullClass (n k) K (𝔛 k) (𝔗 k)))
      atTop ≤ α) :
    Filter.limsup
      (fun k ↦ sSup (ecitRejectProb (ωX k) (ωZ k) (ψ k) (estKernel k) ''
        {PS ∈ MeanSufficientNullClass (n k) K (ωX k) (ωZ k) (estKernel k) |
          IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel k)})) atTop ≤ α := by
  have h_mem_Icc : ∀ᶠ k in atTop,
      sSup (ecitRejectProb (ωX k) (ωZ k) (ψ k) (estKernel k) ''
        {PS ∈ MeanSufficientNullClass (n k) K (ωX k) (ωZ k) (estKernel k) |
          IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel k)}) ∈ Set.Icc (0 : ℝ) 1 ∧
      sSup (citRejectProb (ψ k) '' EmbeddedMeanProductNullClass (n k) K (𝔛 k) (𝔗 k)) ∈
        Set.Icc (0 : ℝ) 1 := by
    filter_upwards [h_ne] with k ⟨PS₀, hPS₀, h_ind₀⟩
    have : IsProbabilityMeasure PS₀ := isProb_of_textNull hPS₀.1
    have hP_le1 : ∀ r ∈ ecitRejectProb (ωX k) (ωZ k) (ψ k) (estKernel k) ''
        {PS ∈ MeanSufficientNullClass (n k) K (ωX k) (ωZ k) (estKernel k) |
          IndepFun Prod.snd Prod.fst (PS ⊗ₘ estKernel k)}, r ≤ 1 := by
      rintro _ ⟨PS, hPS, rfl⟩
      have : IsProbabilityMeasure PS := isProb_of_textNull hPS.1.1; exact measureReal_le_one
    rcases (ae_indepEmbedKernel_mem_productNull (hωX k) (hωZ k) hPS₀ h_ind₀).exists with ⟨θ₀, hθ₀⟩
    exact ⟨⟨measureReal_nonneg.trans (le_csSup ⟨1, hP_le1⟩ ⟨PS₀, ⟨hPS₀, h_ind₀⟩, rfl⟩),
        csSup_le (Set.Nonempty.image _ ⟨PS₀, ⟨hPS₀, h_ind₀⟩⟩) hP_le1⟩,
      ⟨measureReal_nonneg.trans (le_csSup ⟨1, fun _ ↦ citRejectProb_le_one_of_mem_product⟩
          ⟨indepEmbedKernel (ωX k) (ωZ k) PS₀ θ₀, hθ₀, rfl⟩),
        csSup_le (Set.Nonempty.image _ ⟨indepEmbedKernel (ωX k) (ωZ k) PS₀ θ₀, hθ₀⟩)
          fun _ ↦ citRejectProb_le_one_of_mem_product⟩⟩
  refine (Filter.limsup_le_limsup_of_eventually_le_of_mem_Icc
    (h_mem_Icc.mono fun _ h ↦ h.1) (h_mem_Icc.mono fun _ h ↦ h.2) ?_).trans h_asymp
  filter_upwards [h_ne] with k hk
  exact sSup_ecitRejectProb_le_sSup_citRejectProb_mean_product (hωX k) (hωZ k) (hψ k) hk

end MeanECITValidityAndAsymptotics

end Papers.arxiv_2609_00946
