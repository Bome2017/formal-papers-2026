module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20135.TrainingDefs

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.Statistics.Sequential.InformationBound
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Classifier Capacity Limit, Observation Filtration, and Single-Environment Tail Lower Bounds

Formal classifier capacity limit, pushforward Kullback–Leibler suboptimality API, prefix observation
map and filtration identity, two-stage conditional KL chain rule, and single-environment stopping
tail lower bounds from Section 3.2.2 and Step 1 of Appendix F of Chia-Yu Hsu and Shubhanshu
Shekhar, *Classifier-Based Nonparametric Sequential Hypothesis Testing* (`arXiv:2603.20135v1`),
proved under standard Lean axioms.

## Main declarations

* Classifier capacity limit and pushforward KL suboptimality API:
  `Papers.arxiv_2603_20135.HasClassifierCapacityLimit`,
  `Papers.arxiv_2603_20135.hasClassifierCapacityLimit_def`,
  `Papers.arxiv_2603_20135.hasClassifierCapacityLimit_iff`,
  `Papers.arxiv_2603_20135.klDiv_confusionMeasure_le`,
  `Papers.arxiv_2603_20135.optimalClassifierKL_le_toReal_klDiv`,
  `Papers.arxiv_2603_20135.classifierKLSuboptimality_nonneg`,
  `Papers.arxiv_2603_20135.twoPointCapacityGap_le_add_suboptimality`,
  `Papers.arxiv_2603_20135.HasClassifierCapacityLimit.theta_ne_zero`.
* Prefix observation filtration, two-stage KL chain rule, and single-environment tail bounds:
  `Papers.arxiv_2603_20135.classifierObsPrefix`,
  `Papers.arxiv_2603_20135.classifierJointFiltration_eq_comap_classifierObsPrefix`,
  `Papers.arxiv_2603_20135.klDiv_map_classifierObsPrefix`,
  `Papers.arxiv_2603_20135.integrable_toReal_klDiv_confusionMeasure`,
  `Papers.arxiv_2603_20135.toReal_klDiv_map_classifierObsPrefix`,
  `Papers.arxiv_2603_20135.tailProb_pos_and_log_inv_le_of_isLevelAlphaPowerOne`,
  `Papers.arxiv_2603_20135.exp_neg_expected_kl_le_tailProb`,
  `Papers.arxiv_2603_20135.exp_neg_optimalClassifierKL_le_tailProb`.

## Source correspondence

* Section 3.2.2, Assumption 3.11 and Appendix F,
  Assumption F.1: `HasClassifierCapacityLimit`,
  `optimalClassifierKL_le_toReal_klDiv`, `classifierKLSuboptimality_nonneg`,
  `twoPointCapacityGap_le_add_suboptimality`, `HasClassifierCapacityLimit.theta_ne_zero`.
* Appendix F Step 1:
  `classifierObsPrefix`, `classifierJointFiltration_eq_comap_classifierObsPrefix`,
  `klDiv_map_classifierObsPrefix`, `toReal_klDiv_map_classifierObsPrefix`,
  `tailProb_pos_and_log_inv_le_of_isLevelAlphaPowerOne`, `exp_neg_expected_kl_le_tailProb`,
  `exp_neg_optimalClassifierKL_le_tailProb`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-! ### Classifier capacity limit and pushforward KL suboptimality -/

section CapacityLimit
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}

/-- Classifier capacity limit across two distribution tuples `P₀` and `P₁`: the constant $B > 0$
strictly lower bounds the two-point aggregate KL suboptimality gap
$\mathcal{R}_{\nu_0, \nu_1} = \inf_{g \in \mathcal{G}}
(\mathcal{R}(g, \mathbf{P}_0) + \mathcal{R}(g, \mathbf{P}_1))$. -/
def HasClassifierCapacityLimit (𝒢 : Set (𝒳 → Fin (L + 1))) (P₀ P₁ : Fin (L + 1) → Measure 𝒳)
    (θ : Fin (L + 1)) (B : ℝ) : Prop := 0 < B ∧ B < twoPointCapacityGap 𝒢 P₀ P₁ θ
theorem hasClassifierCapacityLimit_def (𝒢 : Set (𝒳 → Fin (L + 1)))
    (P₀ P₁ : Fin (L + 1) → Measure 𝒳) (θ : Fin (L + 1)) (B : ℝ) :
    HasClassifierCapacityLimit 𝒢 P₀ P₁ θ B = (0 < B ∧ B < twoPointCapacityGap 𝒢 P₀ P₁ θ) := rfl
@[simp, grind =] theorem hasClassifierCapacityLimit_iff {𝒢 : Set (𝒳 → Fin (L + 1))}
    {P₀ P₁ : Fin (L + 1) → Measure 𝒳} {θ : Fin (L + 1)} {B : ℝ} :
    HasClassifierCapacityLimit 𝒢 P₀ P₁ θ B ↔ 0 < B ∧ B < twoPointCapacityGap 𝒢 P₀ P₁ θ := Iff.rfl

/-- Data-processing inequality for `confusionMeasure`: pushing forward finite measures `P 0` and
`P θ` along a measurable classifier `g` never increases Kullback–Leibler divergence. -/
theorem klDiv_confusionMeasure_le (P : Fin (L + 1) → Measure 𝒳) {θ : Fin (L + 1)}
    [IsFiniteMeasure (P 0)] [IsFiniteMeasure (P θ)] {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) :
    klDiv (confusionMeasure P g 0) (confusionMeasure P g θ) ≤ klDiv (P 0) (P θ) := by
  rw [confusionMeasure_def, confusionMeasure_def]; exact klDiv_map_le (P 0) (P θ) hg

/-- Finiteness of `klDiv (P 0) (P θ)` transfers to `confusionMeasure` for every measurable `g`. -/
theorem klDiv_confusionMeasure_ne_top {P : Fin (L + 1) → Measure 𝒳} {θ : Fin (L + 1)}
    [IsFiniteMeasure (P 0)] [IsFiniteMeasure (P θ)] (hkl : klDiv (P 0) (P θ) ≠ ⊤)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) :
    klDiv (confusionMeasure P g 0) (confusionMeasure P g θ) ≠ ⊤ :=
  ne_top_of_le_ne_top hkl (klDiv_confusionMeasure_le P hg)

/-- Real-valued data-processing inequality for `confusionMeasure` when `klDiv (P 0) (P θ) ≠ ⊤`. -/
theorem toReal_klDiv_confusionMeasure_le {P : Fin (L + 1) → Measure 𝒳} {θ : Fin (L + 1)}
    [IsFiniteMeasure (P 0)] [IsFiniteMeasure (P θ)] (hkl : klDiv (P 0) (P θ) ≠ ⊤)
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) :
    (klDiv (confusionMeasure P g 0) (confusionMeasure P g θ)).toReal ≤
      (klDiv (P 0) (P θ)).toReal := ENNReal.toReal_mono hkl (klDiv_confusionMeasure_le P hg)

/-- `optimalClassifierKL 𝒢 P θ` is always nonnegative. -/
theorem optimalClassifierKL_nonneg (𝒢 : Set (𝒳 → Fin (L + 1))) (P : Fin (L + 1) → Measure 𝒳)
    (θ : Fin (L + 1)) : 0 ≤ optimalClassifierKL 𝒢 P θ :=
  optimalClassifierKL_def 𝒢 P θ ▸ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg

/-- Data-processing upper bound $D^*(\mathbf{P}) \le D(P_0 \Vert P_\theta)$ for a measurable
classifier family $\mathcal{G}$ when `klDiv (P 0) (P θ) ≠ ⊤`. -/
theorem optimalClassifierKL_le_toReal_klDiv {𝒢 : Set (𝒳 → Fin (L + 1))}
    (h𝒢 : ∀ g ∈ 𝒢, Measurable g) {P : Fin (L + 1) → Measure 𝒳} {θ : Fin (L + 1)}
    [IsFiniteMeasure (P 0)] [IsFiniteMeasure (P θ)] (hkl : klDiv (P 0) (P θ) ≠ ⊤) :
    optimalClassifierKL 𝒢 P θ ≤ (klDiv (P 0) (P θ)).toReal :=
  optimalClassifierKL_def 𝒢 P θ ▸ Real.sSup_le
    (fun _ ⟨g, hg, hr⟩ ↦ hr ▸ toReal_klDiv_confusionMeasure_le hkl (h𝒢 g hg)) ENNReal.toReal_nonneg

/-- Every classifier $g \in \mathcal{G}$ has pushforward KL divergence at most
`optimalClassifierKL 𝒢 P θ` when $\mathcal{G}$ consists of measurable classifiers and
`klDiv (P 0) (P θ) ≠ ⊤`. -/
theorem toReal_klDiv_confusionMeasure_le_optimalClassifierKL {𝒢 : Set (𝒳 → Fin (L + 1))}
    (h𝒢 : ∀ g ∈ 𝒢, Measurable g) {P : Fin (L + 1) → Measure 𝒳} {θ : Fin (L + 1)}
    [IsFiniteMeasure (P 0)] [IsFiniteMeasure (P θ)] (hkl : klDiv (P 0) (P θ) ≠ ⊤)
    {g : 𝒳 → Fin (L + 1)} (hg : g ∈ 𝒢) :
    (klDiv (confusionMeasure P g 0) (confusionMeasure P g θ)).toReal ≤
      optimalClassifierKL 𝒢 P θ :=
  optimalClassifierKL_def 𝒢 P θ ▸ le_csSup ⟨(klDiv (P 0) (P θ)).toReal, fun _ ⟨g', hg', hr⟩ ↦
    hr ▸ toReal_klDiv_confusionMeasure_le hkl (h𝒢 g' hg')⟩ ⟨g, hg, rfl⟩

/-- Nonnegativity $\mathcal{R}(g, \mathbf{P}) \ge 0$ of the KL suboptimality gap on
$g \in \mathcal{G}$. -/
theorem classifierKLSuboptimality_nonneg {𝒢 : Set (𝒳 → Fin (L + 1))} (h𝒢 : ∀ g ∈ 𝒢, Measurable g)
    {P : Fin (L + 1) → Measure 𝒳} {θ : Fin (L + 1)} [IsFiniteMeasure (P 0)] [IsFiniteMeasure (P θ)]
    (hkl : klDiv (P 0) (P θ) ≠ ⊤) {g : 𝒳 → Fin (L + 1)} (hg : g ∈ 𝒢) :
    0 ≤ classifierKLSuboptimality 𝒢 P θ g :=
  classifierKLSuboptimality_def 𝒢 P θ g ▸
    sub_nonneg.mpr (toReal_klDiv_confusionMeasure_le_optimalClassifierKL h𝒢 hkl hg)

/-- Nonnegativity of `twoPointCapacityGap 𝒢 P₀ P₁ θ` under finite null-vs-alternative KL
divergences and measurable $\mathcal{G}$. -/
theorem twoPointCapacityGap_nonneg {𝒢 : Set (𝒳 → Fin (L + 1))} (h𝒢 : ∀ g ∈ 𝒢, Measurable g)
    {P₀ P₁ : Fin (L + 1) → Measure 𝒳} {θ : Fin (L + 1)} [IsFiniteMeasure (P₀ 0)]
    [IsFiniteMeasure (P₀ θ)] [IsFiniteMeasure (P₁ 0)] [IsFiniteMeasure (P₁ θ)]
    (hkl₀ : klDiv (P₀ 0) (P₀ θ) ≠ ⊤) (hkl₁ : klDiv (P₁ 0) (P₁ θ) ≠ ⊤) :
    0 ≤ twoPointCapacityGap 𝒢 P₀ P₁ θ :=
  twoPointCapacityGap_def 𝒢 P₀ P₁ θ ▸ Real.sInf_nonneg fun _ ⟨_, hg, hr⟩ ↦ hr ▸ add_nonneg
    (classifierKLSuboptimality_nonneg h𝒢 hkl₀ hg) (classifierKLSuboptimality_nonneg h𝒢 hkl₁ hg)

/-- For every $g \in \mathcal{G}$, `twoPointCapacityGap 𝒢 P₀ P₁ θ` lower bounds the aggregate
suboptimality $\mathcal{R}(g, \mathbf{P}_0) + \mathcal{R}(g, \mathbf{P}_1)$. -/
theorem twoPointCapacityGap_le_add_suboptimality {𝒢 : Set (𝒳 → Fin (L + 1))}
    (h𝒢 : ∀ g ∈ 𝒢, Measurable g) {P₀ P₁ : Fin (L + 1) → Measure 𝒳} {θ : Fin (L + 1)}
    [IsFiniteMeasure (P₀ 0)] [IsFiniteMeasure (P₀ θ)] [IsFiniteMeasure (P₁ 0)]
    [IsFiniteMeasure (P₁ θ)] (hkl₀ : klDiv (P₀ 0) (P₀ θ) ≠ ⊤) (hkl₁ : klDiv (P₁ 0) (P₁ θ) ≠ ⊤)
    {g : 𝒳 → Fin (L + 1)} (hg : g ∈ 𝒢) : twoPointCapacityGap 𝒢 P₀ P₁ θ ≤
      classifierKLSuboptimality 𝒢 P₀ θ g + classifierKLSuboptimality 𝒢 P₁ θ g := by
  rw [twoPointCapacityGap_def]; refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩; rintro _ ⟨g', hg', rfl⟩
  exact add_nonneg (classifierKLSuboptimality_nonneg h𝒢 hkl₀ hg')
    (classifierKLSuboptimality_nonneg h𝒢 hkl₁ hg')

/-- `HasClassifierCapacityLimit` forces the classifier family $\mathcal{G}$ to be nonempty. -/
theorem HasClassifierCapacityLimit.nonempty {𝒢 : Set (𝒳 → Fin (L + 1))}
    {P₀ P₁ : Fin (L + 1) → Measure 𝒳} {θ : Fin (L + 1)} {B : ℝ}
    (h : HasClassifierCapacityLimit 𝒢 P₀ P₁ θ B) : 𝒢.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hasClassifierCapacityLimit_iff, twoPointCapacityGap_def, hemp, Set.image_empty,
    Real.sInf_empty] at h
  exact lt_asymm h.1 h.2

/-- Under finite null measures `P₀ 0` and `P₁ 0`, `HasClassifierCapacityLimit 𝒢 P₀ P₁ θ B`
forces $\theta \neq 0$. -/
theorem HasClassifierCapacityLimit.theta_ne_zero {𝒢 : Set (𝒳 → Fin (L + 1))}
    {P₀ P₁ : Fin (L + 1) → Measure 𝒳} {θ : Fin (L + 1)} {B : ℝ}
    [IsFiniteMeasure (P₀ 0)] [IsFiniteMeasure (P₁ 0)]
    (h : HasClassifierCapacityLimit 𝒢 P₀ P₁ θ B) : θ ≠ 0 := by
  rintro rfl
  have hself (Q : Fin (L + 1) → Measure 𝒳) [IsFiniteMeasure (Q 0)] (g : 𝒳 → Fin (L + 1)) :
      (klDiv (confusionMeasure Q g 0) (confusionMeasure Q g 0)).toReal = 0 := by
    have : IsFiniteMeasure (confusionMeasure Q g 0) :=
      confusionMeasure_def Q g 0 ▸ Measure.isFiniteMeasure_map (Q 0) g
    simp
  have hsub (Q : Fin (L + 1) → Measure 𝒳) [IsFiniteMeasure (Q 0)] (g : 𝒳 → Fin (L + 1)) :
      classifierKLSuboptimality 𝒢 Q 0 g = 0 := by
    simp [classifierKLSuboptimality_def, optimalClassifierKL_def, hself, h.nonempty.image_const]
  have hgap : twoPointCapacityGap 𝒢 P₀ P₁ 0 = 0 := by
    simp [twoPointCapacityGap_def, hsub, h.nonempty.image_const]
  exact lt_asymm h.1 (hgap ▸ h.2)
end CapacityLimit

/-! ### Step 1: Prefix observation map, two-stage KL chain rule, and single-environment bound -/

section ObsPrefixDef
variable {𝒳 : Type*} {L N : ℕ}

/-- Prefix observation map $(T, X) \mapsto (T, (\phi(T)(X_0), \ldots, \phi(T)(X_{n-1})))$
induced by a learning policy $\phi$ at horizon $n$. -/
def classifierObsPrefix (φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) (n : ℕ)
    (ω : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) :
    (Fin (L + 1) → Fin N → 𝒳) × (Fin n → Fin (L + 1)) := (ω.1, fun k : Fin n ↦ φ ω.1 (ω.2 k))
theorem classifierObsPrefix_def (φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) (n : ℕ)
    (ω : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) :
    classifierObsPrefix φ n ω = (ω.1, fun k : Fin n ↦ φ ω.1 (ω.2 k)) := rfl
@[simp, grind =] theorem classifierObsPrefix_apply
    (φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) (n : ℕ)
    (ω : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) :
    classifierObsPrefix φ n ω = (ω.1, fun k : Fin n ↦ φ ω.1 (ω.2 k)) := rfl
end ObsPrefixDef

section StepOneSingleEnvironment
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {L N : ℕ}

/-- Joint measurability of $\phi$ implies measurability of `classifierObsPrefix φ n`. -/
theorem measurable_classifierObsPrefix {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2)) (n : ℕ) :
    Measurable (classifierObsPrefix φ n) :=
  measurable_fst.prodMk <| Measurable.of_eval fun k ↦
    hφ.comp (measurable_fst.prodMk ((measurable_pi_apply (k : ℕ)).comp measurable_snd))

/-- `classifierJointFiltration φ hφ n` coincides with the $\sigma$-algebra pulled back along
`classifierObsPrefix φ n`. -/
theorem classifierJointFiltration_eq_comap_classifierObsPrefix
    {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2)) (n : ℕ) :
    classifierJointFiltration φ hφ n =
      MeasurableSpace.comap (classifierObsPrefix φ n) inferInstance := by
  rw [classifierJointFiltration_def]
  change _ = ((inferInstance : MeasurableSpace _).prod (inferInstance : MeasurableSpace _)).comap
    (fun ω : (Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳) ↦ (ω.1, fun k : Fin n ↦ φ ω.1 (ω.2 k)))
  rw [MeasurableSpace.comap_prodMk]; congr 1; rw [MeasurableSpace.comap_process_pi]
  exact le_antisymm (iSup₂_le fun k hk ↦ le_iSup_of_le (⟨k, hk⟩ : Fin n) le_rfl)
    (iSup_le fun (k : Fin n) ↦ le_iSup₂_of_le (k : ℕ) k.2 le_rfl)

private noncomputable def classifierObsKernel (P : Fin (L + 1) → Measure 𝒳)
    {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2)) (n : ℕ)
    (m : Fin (L + 1)) [IsProbabilityMeasure (P m)] :
    Kernel (Fin (L + 1) → Fin N → 𝒳) (Fin n → Fin (L + 1)) where
  toFun T := Measure.pi fun _ : Fin n ↦ confusionMeasure P (φ T) m
  measurable' := by
    let ν : Measure (Fin n → 𝒳) := Measure.pi fun _ : Fin n ↦ P m
    let ψ : ((Fin (L + 1) → Fin N → 𝒳) × (Fin n → 𝒳)) → (Fin n → Fin (L + 1)) :=
      fun p k ↦ φ p.1 (p.2 k)
    have hψ : Measurable ψ := Measurable.of_eval fun k ↦
      hφ.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heval (T : Fin (L + 1) → Fin N → 𝒳) :
        (Measure.pi fun _ : Fin n ↦ confusionMeasure P (φ T) m) s =
          ∫⁻ Y, (ψ ⁻¹' s).indicator 1 (T, Y) ∂ν := by
      have hφT : Measurable (φ T) := hφ.of_uncurry_left
      have hψT : Measurable (fun Y : Fin n → 𝒳 ↦ ψ (T, Y)) := hψ.comp measurable_prodMk_left
      have hmap : (Measure.pi fun _ : Fin n ↦ confusionMeasure P (φ T) m) =
          ν.map (fun Y ↦ ψ (T, Y)) := by
        simp_rw [confusionMeasure_def]; exact (Measure.pi_map_pi fun _ ↦ hφT.aemeasurable).symm
      rw [hmap, Measure.map_apply hψT hs, ← lintegral_indicator_one (hψT hs)]; rfl
    simp_rw [heval]
    exact Measurable.lintegral_prod_right' (measurable_const.indicator (hψ hs))

private instance instIsMarkovKernelClassifierObsKernel (P : Fin (L + 1) → Measure 𝒳)
    {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2)) (n : ℕ)
    (m : Fin (L + 1)) [IsProbabilityMeasure (P m)] :
    IsMarkovKernel (classifierObsKernel P hφ n m) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩

private lemma map_offlineOnlineMeasure_classifierObsPrefix_eq_compProd
    (P : Fin (L + 1) → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2)) (n : ℕ)
    (m : Fin (L + 1)) : (offlineOnlineMeasure P N m).map (classifierObsPrefix φ n) =
      (offlineMeasure P N) ⊗ₘ classifierObsKernel P hφ n m := by
  let proj : (ℕ → 𝒳) → (Fin n → 𝒳) := fun X k ↦ X k
  let step2 : ((Fin (L + 1) → Fin N → 𝒳) × (Fin n → 𝒳)) →
      (Fin (L + 1) → Fin N → 𝒳) × (Fin n → Fin (L + 1)) :=
    fun p ↦ (p.1, fun k : Fin n ↦ φ p.1 (p.2 k))
  have hproj : Measurable proj := Measurable.of_eval fun k ↦ measurable_pi_apply (k : ℕ)
  have hstep2 : Measurable step2 := measurable_fst.prodMk <| Measurable.of_eval fun k ↦
    hφ.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have honline : (onlineMeasure P m).map proj = Measure.pi fun _ : Fin n ↦ P m := by
    rw [onlineMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]
  rw [show classifierObsPrefix φ n = step2 ∘ Prod.map id proj from rfl,
    ← Measure.map_map hstep2 (measurable_id.prodMap hproj), offlineOnlineMeasure_def,
    ← Measure.map_prod_map _ _ measurable_id hproj, Measure.map_id, honline]
  ext s hs
  rw [Measure.map_apply hstep2 hs, Measure.compProd_apply hs, Measure.prod_apply (hstep2 hs)]
  refine lintegral_congr fun T ↦ ?_
  have hφT : Measurable (φ T) := hφ.of_uncurry_left
  have hY : Measurable (fun Y : Fin n → 𝒳 ↦ fun k : Fin n ↦ φ T (Y k)) :=
    Measurable.of_eval fun k ↦ hφT.comp (measurable_pi_apply k)
  change (Measure.pi fun _ : Fin n ↦ P m) ((fun Y k ↦ φ T (Y k)) ⁻¹' (Prod.mk T ⁻¹' s)) =
    (Measure.pi fun _ : Fin n ↦ confusionMeasure P (φ T) m) (Prod.mk T ⁻¹' s)
  rw [← Measure.map_apply hY (measurable_prodMk_left hs),
    Measure.pi_map_pi fun _ ↦ hφT.aemeasurable]
  simp_rw [confusionMeasure_def]

private lemma measurable_klDiv_confusionMeasure (P : Fin (L + 1) → Measure 𝒳)
    {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2))
    (m θ : Fin (L + 1)) [IsProbabilityMeasure (P m)] [IsProbabilityMeasure (P θ)] :
    Measurable (fun T ↦ klDiv (confusionMeasure P (φ T) m) (confusionMeasure P (φ T) θ)) := by
  have heq : (fun T ↦ klDiv (confusionMeasure P (φ T) m) (confusionMeasure P (φ T) θ)) =
      fun T ↦ klDiv (classifierObsKernel P hφ 1 m T) (classifierObsKernel P hφ 1 θ T) :=
    funext fun T ↦ by
      change _ = klDiv (Measure.pi fun _ : Fin 1 ↦ confusionMeasure P (φ T) m)
        (Measure.pi fun _ : Fin 1 ↦ confusionMeasure P (φ T) θ)
      rw [klDiv_pi_const, Fintype.card_fin, Nat.cast_one, one_mul]
  rw [heq]; exact Kernel.measurable_klDiv _ _

/-- **Two-stage Kullback–Leibler chain rule (`ℝ≥0∞` form)**: the KL divergence between the null and
alternative laws of `classifierObsPrefix φ n` equals $n$ times the offline expectation of
$D(\mathbf{p}_0^{\phi(T)} \Vert \mathbf{p}_\theta^{\phi(T)})$. -/
theorem klDiv_map_classifierObsPrefix (P : Fin (L + 1) → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2))
    (θ : Fin (L + 1)) (n : ℕ) :
    klDiv ((offlineOnlineMeasure P N 0).map (classifierObsPrefix φ n))
        ((offlineOnlineMeasure P N θ).map (classifierObsPrefix φ n)) =
      (n : ℝ≥0∞) * ∫⁻ T, klDiv (confusionMeasure P (φ T) 0) (confusionMeasure P (φ T) θ)
        ∂(offlineMeasure P N) := by
  rw [map_offlineOnlineMeasure_classifierObsPrefix_eq_compProd P hφ n 0,
    map_offlineOnlineMeasure_classifierObsPrefix_eq_compProd P hφ n θ, TauCeti.klDiv_compProd_right]
  have hpt (T : Fin (L + 1) → Fin N → 𝒳) :
      klDiv (classifierObsKernel P hφ n 0 T) (classifierObsKernel P hφ n θ T) =
        (n : ℝ≥0∞) * klDiv (confusionMeasure P (φ T) 0) (confusionMeasure P (φ T) θ) := by
    change klDiv (Measure.pi _) (Measure.pi _) = _; rw [klDiv_pi_const, Fintype.card_fin]
  simp_rw [hpt]; exact lintegral_const_mul (n : ℝ≥0∞) (measurable_klDiv_confusionMeasure P hφ 0 θ)

/-- When `klDiv (P 0) (P θ) ≠ ⊤`, the pushforward divergence
$T \mapsto D(\mathbf{p}_0^{\phi(T)} \Vert \mathbf{p}_\theta^{\phi(T)})$ is Bochner-integrable under
`offlineMeasure P N`. -/
theorem integrable_toReal_klDiv_confusionMeasure (P : Fin (L + 1) → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2))
    {θ : Fin (L + 1)} (hkl : klDiv (P 0) (P θ) ≠ ⊤) : Integrable
      (fun T ↦ (klDiv (confusionMeasure P (φ T) 0) (confusionMeasure P (φ T) θ)).toReal)
      (offlineMeasure P N) := by
  refine Integrable.of_bound
    (measurable_klDiv_confusionMeasure P hφ 0 θ).ennreal_toReal.aestronglyMeasurable
    (klDiv (P 0) (P θ)).toReal (ae_of_all _ fun _ ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact toReal_klDiv_confusionMeasure_le hkl hφ.of_uncurry_left

/-- **Two-stage Kullback–Leibler chain rule (`ℝ` form)**: when `klDiv (P 0) (P θ) ≠ ⊤`, the real
KL divergence between the null and alternative laws of `classifierObsPrefix φ n` equals
$n \, \mathbb{E}_T[D(\mathbf{p}_0^{\phi(T)} \Vert \mathbf{p}_\theta^{\phi(T)})]$. -/
theorem toReal_klDiv_map_classifierObsPrefix (P : Fin (L + 1) → Measure 𝒳)
    [∀ i, IsProbabilityMeasure (P i)] {φ : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hφ : Measurable (fun p : (Fin (L + 1) → Fin N → 𝒳) × 𝒳 ↦ φ p.1 p.2))
    {θ : Fin (L + 1)} (hkl : klDiv (P 0) (P θ) ≠ ⊤) (n : ℕ) :
    (klDiv ((offlineOnlineMeasure P N 0).map (classifierObsPrefix φ n))
        ((offlineOnlineMeasure P N θ).map (classifierObsPrefix φ n))).toReal =
      (n : ℝ) * ∫ T, (klDiv (confusionMeasure P (φ T) 0) (confusionMeasure P (φ T) θ)).toReal
        ∂(offlineMeasure P N) := by
  rw [klDiv_map_classifierObsPrefix P hφ θ n, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    integral_toReal (measurable_klDiv_confusionMeasure P hφ 0 θ).aemeasurable
      (ae_of_all _ fun _ ↦ (klDiv_confusionMeasure_ne_top hkl hφ.of_uncurry_left).lt_top)]

private lemma mul_log_inv_le_binaryKLDiv_add_log_two {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo 0 1) : p * Real.log (1 / q) ≤ binaryKLDiv p q + Real.log 2 := by
  have hbin : Real.binEntropy p ≤ Real.log 2 := by
    rw [← Real.binEntropy_two_inv]; rcases le_total p 2⁻¹ with hp2 | hp2
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp.1, hp2⟩ ⟨by norm_num, le_rfl⟩ hp2
    · exact Real.binEntropy_strictAntiOn.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hp2, hp.2⟩ hp2
  have hmul_div {x y : ℝ} (hy : y ≠ 0) : x * Real.log (x / y) = x * Real.log x - x * Real.log y :=
    by by_cases hx : x = 0 <;> [simp [hx]; (rw [Real.log_div hx hy]; ring)]
  have hdecomp : binaryKLDiv p q + Real.binEntropy p + (1 - p) * Real.log (1 - q) =
      p * Real.log (1 / q) := by
    rw [binaryKLDiv_def, hmul_div hq.1.ne', hmul_div (sub_pos.mpr hq.2).ne',
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      one_div, Real.log_inv]; ring
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2)
    (Real.log_nonpos (sub_pos.mpr hq.2).le (by linarith [hq.1]))]

/-- **Single-environment logarithmic tail bound**: for any level-$\alpha$ power-one
classifier-based sequential test $\pi = (\phi, \tau)$ ($\alpha \in (0, 1)$) under tuple $P$ with
`klDiv (P 0) (P θ) ≠ ⊤`, $\mathbb{P}_{P, \theta}(\tau > n) > 0$ and $\log(1 /
\mathbb{P}_{P, \theta}(\tau > n)) \le \frac{1}{1 - \alpha}(n \, \mathbb{E}_T[
D(\mathbf{p}_0^{\phi(T)} \Vert \mathbf{p}_\theta^{\phi(T)})] + \log 2)$. -/
theorem tailProb_pos_and_log_inv_le_of_isLevelAlphaPowerOne
    {𝒢 : Set (𝒳 → Fin (L + 1))} (P : Fin (L + 1) → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {π : ((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)}
    (hπ : IsClassifierSeqTest (N := N) 𝒢 π) (hlev : IsLevelAlphaPowerOne (N := N) P α π.2)
    {θ : Fin (L + 1)} (hkl : klDiv (P 0) (P θ) ≠ ⊤) (n : ℕ) :
    0 < (offlineOnlineMeasure P N θ).real {ω | (n : WithTop ℕ) < π.2 ω} ∧
      Real.log (1 / (offlineOnlineMeasure P N θ).real {ω | (n : WithTop ℕ) < π.2 ω}) ≤
        (1 / (1 - α)) * ((n : ℝ) * ∫ T, (klDiv (confusionMeasure P (π.1 T) 0)
          (confusionMeasure P (π.1 T) θ)).toReal ∂(offlineMeasure P N) + Real.log 2) := by
  obtain ⟨_, hφ, hτ⟩ := isClassifierSeqTest_iff.mp hπ
  let obs := classifierObsPrefix π.1 n
  have hobs : Measurable obs := measurable_classifierObsPrefix hφ n
  let A : Set ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) := {ω | (n : WithTop ℕ) < π.2 ω}
  have hA_filt : MeasurableSet[classifierJointFiltration π.1 hφ n] A :=
    (show {ω | π.2 ω ≤ (n : WithTop ℕ)}ᶜ = A by ext ω; simp [A]) ▸ (hτ n).compl
  rw [classifierJointFiltration_eq_comap_classifierObsPrefix hφ n] at hA_filt
  obtain ⟨B, hB, hpre⟩ := hA_filt
  let μ₀ := (offlineOnlineMeasure P N 0).map obs; let μ₁ := (offlineOnlineMeasure P N θ).map obs
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hobs.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hobs.aemeasurable).mpr inferInstance
  have hp_eq : μ₀.real B = (offlineOnlineMeasure P N 0).real A := by
    rw [map_measureReal_apply hobs hB, hpre]
  have hq_eq : μ₁.real B = (offlineOnlineMeasure P N θ).real A := by
    rw [map_measureReal_apply hobs hB, hpre]
  have hp_ge : 1 - α ≤ μ₀.real B := by
    rw [hp_eq]
    have hcompl := probReal_compl_eq_one_sub (μ := offlineOnlineMeasure P N 0) (hpre ▸ hobs hB)
    have hsub : Aᶜ ⊆ {ω | π.2 ω < ⊤} := fun _ hω ↦ (not_lt.mp hω).trans_lt (WithTop.coe_lt_top n)
    linarith [(measureReal_mono hsub).trans (isLevelAlphaPowerOne_iff.mp hlev).1]
  have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
  have hp_pos : 0 < μ₀.real B := h1mα.trans_le hp_ge
  have hp_le1 : μ₀.real B ≤ 1 := (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ
  have hq_le1 : μ₁.real B ≤ 1 := (measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ
  have hkl_obs_ne : klDiv μ₀ μ₁ ≠ ⊤ := by
    rw [klDiv_map_classifierObsPrefix P hφ θ n]
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ne_top_of_le_ne_top ?_
      (lintegral_mono fun _ ↦ klDiv_confusionMeasure_le P (θ := θ) hφ.of_uncurry_left))
    rw [lintegral_const, measure_univ, mul_one]; exact hkl
  have hq_pos : 0 < μ₁.real B := by
    refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hkl_obs_ne ?_
    have hle := binaryKL_measureReal_le_klDiv μ₀ μ₁ hB
    have hq0 : (⟨μ₁.real B, by simp⟩ : unitInterval) = 0 := Subtype.ext h0.symm
    have hp_ne0 : (⟨μ₀.real B, by simp⟩ : unitInterval) ≠ 0 :=
      fun h ↦ hp_pos.ne' (congrArg Subtype.val h)
    rw [hq0, binaryKL_zero_right, ite_eq_right_iff.mpr fun h ↦ (hp_ne0 h).elim] at hle
    exact top_le_iff.mp hle
  refine ⟨hq_eq ▸ hq_pos, ?_⟩
  rw [← hq_eq, ← toReal_klDiv_map_classifierObsPrefix P hφ hkl n]
  rcases hq_le1.eq_or_lt with hq1 | hq_lt1
  · rw [hq1, div_one, Real.log_one]
    exact mul_nonneg (one_div_pos.mpr h1mα).le
      (add_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le)
  · have hlog_nn : 0 ≤ Real.log (1 / μ₁.real B) :=
      Real.log_nonneg ((one_le_div hq_pos).mpr hq_lt1.le)
    have hmul_le : (1 - α) * Real.log (1 / μ₁.real B) ≤ (klDiv μ₀ μ₁).toReal + Real.log 2 := by
      linarith [mul_le_mul_of_nonneg_right hp_ge hlog_nn,
        mul_log_inv_le_binaryKLDiv_add_log_two ⟨hp_pos.le, hp_le1⟩ ⟨hq_pos, hq_lt1⟩,
        binaryKLDiv_measureReal_le_toReal_klDiv hB ⟨hq_pos, hq_lt1⟩ hkl_obs_ne]
    rw [one_div (1 - α), inv_mul_eq_div, le_div_iff₀ h1mα]; linarith

/-- Exponential form of the single-environment tail bound in terms of the offline expected
pushforward KL divergence. -/
theorem exp_neg_expected_kl_le_tailProb
    {𝒢 : Set (𝒳 → Fin (L + 1))} (P : Fin (L + 1) → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {π : ((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)}
    (hπ : IsClassifierSeqTest (N := N) 𝒢 π) (hlev : IsLevelAlphaPowerOne (N := N) P α π.2)
    {θ : Fin (L + 1)} (hkl : klDiv (P 0) (P θ) ≠ ⊤) (n : ℕ) :
    Real.exp (-(1 / (1 - α)) * ((n : ℝ) * ∫ T, (klDiv (confusionMeasure P (π.1 T) 0)
      (confusionMeasure P (π.1 T) θ)).toReal ∂(offlineMeasure P N) + Real.log 2)) ≤
        (offlineOnlineMeasure P N θ).real {ω | (n : WithTop ℕ) < π.2 ω} := by
  obtain ⟨hq_pos, hlog_le⟩ := tailProb_pos_and_log_inv_le_of_isLevelAlphaPowerOne P hα hπ hlev hkl n
  rw [one_div, Real.log_inv] at hlog_le
  rw [← Real.exp_log hq_pos]; exact Real.exp_le_exp.mpr (by linarith)

/-- **Single-environment exponential lower bound**: when every classifier in $\mathcal{G}$ is
measurable and `klDiv (P 0) (P θ) ≠ ⊤`, any level-$\alpha$ power-one classifier-based sequential
test satisfies $\mathbb{P}_{P, \theta}(\tau > n) \ge \exp\!\left(-\frac{1}{1 - \alpha}
(n \, D^*(\mathbf{P}) + \log 2)\right)$. -/
theorem exp_neg_optimalClassifierKL_le_tailProb
    {𝒢 : Set (𝒳 → Fin (L + 1))} (h𝒢 : ∀ g ∈ 𝒢, Measurable g)
    (P : Fin (L + 1) → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)] {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {π : ((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)}
    (hπ : IsClassifierSeqTest (N := N) 𝒢 π) (hlev : IsLevelAlphaPowerOne (N := N) P α π.2)
    {θ : Fin (L + 1)} (hkl : klDiv (P 0) (P θ) ≠ ⊤) (n : ℕ) :
    Real.exp (-(1 / (1 - α)) * ((n : ℝ) * optimalClassifierKL 𝒢 P θ + Real.log 2)) ≤
      (offlineOnlineMeasure P N θ).real {ω | (n : WithTop ℕ) < π.2 ω} := by
  obtain ⟨hπ𝒢, hφ, _⟩ := isClassifierSeqTest_iff.mp hπ
  have hexp_le : ∫ T, (klDiv (confusionMeasure P (π.1 T) 0)
      (confusionMeasure P (π.1 T) θ)).toReal ∂(offlineMeasure P N) ≤ optimalClassifierKL 𝒢 P θ :=
    (integral_mono (integrable_toReal_klDiv_confusionMeasure P hφ hkl) (integrable_const _) fun T ↦
      toReal_klDiv_confusionMeasure_le_optimalClassifierKL h𝒢 hkl (hπ𝒢 T)).trans_eq (by simp)
  have h1mα : 0 ≤ 1 / (1 - α) := (one_div_pos.mpr (sub_pos.mpr hα.2)).le
  have hmul := mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n)
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans
    (exp_neg_expected_kl_le_tailProb P hα hπ hlev hkl n)
end StepOneSingleEnvironment

end Papers.arxiv_2603_20135
