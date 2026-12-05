module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Jiaojiao Jiang, Junbin
   Gao, "The Exact Worst-Case Tail Probability under Bounded Kurtosis", arXiv:2607.05226,
   https://arxiv.org/abs/2607.05226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import PaperLib.Probability.Concentration.Cantelli
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.Moments.FourthMomentDeviation

/-!
# Moment Classes, Boundary Curves, Certificates, and Weak Duality under Bounded Kurtosis

Foundational definitions and APIs for worst-case tail probabilities under bounded kurtosis:
`boundedKurtosisClass` ($\mathcal{C}(\kappa)$), `boundedKurtosisEqClass`
($\mathcal{C}^{=}(\kappa)$), pushforward and standardization bridges, `symmRademacherProb`;
worst-case tail suprema `tailSupOne`, `tailSupTwo`, `tailSupOneEq`; boundary curves `tongueLeft`
($b(\kappa)$), `tongueRight` ($c(\kappa)$), `cantelliKurtosis` ($\kappa_{\mathrm{c}}(t)$),
`plateauKappaMax`, `endpointKappaStar`, `plateauLeft`, `regimeTwoValue`, `plateauValue`,
`endpointValue`, and `tongue_equiv`; and SOS certificates `OneSidedCert`, `TwoSidedCert`, weak
duality (`lem_weak_duality_oneSided`, `lem_weak_duality_twoSided`), `HasExactCertOfDegree`, and
`proofDegree`.

## Main declarations

- `Papers.arxiv_2607_05226.boundedKurtosisClass`, `boundedKurtosisEqClass`,
  `symmRademacherProb`, `map_mem_boundedKurtosisClass_iff`,
  `standardize_mem_boundedKurtosisClass`, `boundedKurtosisClass_nonempty`,
  `one_le_fourthMoment_of_mem_boundedKurtosisClass`, `boundedKurtosisClass_empty_of_lt_one`.
- `Papers.arxiv_2607_05226.tailSupOne`, `tailSupTwo`, `tailSupOneEq`.
- `Papers.arxiv_2607_05226.tongueLeft`, `tongueRight`, `cantelliKurtosis`,
  `plateauKappaMax`, `endpointKappaStar`, `plateauLeft`, `regimeTwoValue`, `plateauValue`,
  `endpointValue`, `tongue_equiv`, `plateauLeft_le_tongueLeft_iff`, `plateauLeft_le_zero_iff`,
  `gluing_endpoint_plateau`.
- `Papers.arxiv_2607_05226.OneSidedCert`, `TwoSidedCert`, `lem_weak_duality_oneSided`,
  `lem_weak_duality_twoSided`, `HasExactCertOfDegree`, `proofDegree`.

## Source correspondence

- `sections/2_prelim.tex`: `\label{asm:class}`, `\label{def:pd}`.
- `sections/9_appendix.tex`: `\label{lem:tongue-equiv}`.
- `sections/9d_eqclass.tex`: `\label{app:eqclass}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_05226

/-! ### Bounded-kurtosis classes and random-variable bridges -/

section BoundedKurtosisClass

/-- The class $\mathcal{C}(\kappa)$ of Borel probability measures on $\mathbb{R}$ in $L^4$ with
mean $0$, variance $1$, and fourth moment at most $\kappa$. -/
def boundedKurtosisClass (κ : ℝ) : Set (ProbabilityMeasure ℝ) :=
  {μ : ProbabilityMeasure ℝ | MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) ∧
    ∫ x, x ∂(μ : Measure ℝ) = 0 ∧ ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1 ∧
    ∫ x, x ^ 4 ∂(μ : Measure ℝ) ≤ κ}
lemma boundedKurtosisClass_def (κ : ℝ) : boundedKurtosisClass κ =
    {μ : ProbabilityMeasure ℝ | MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) ∧
      ∫ x, x ∂(μ : Measure ℝ) = 0 ∧ ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1 ∧
      ∫ x, x ^ 4 ∂(μ : Measure ℝ) ≤ κ} := rfl
@[simp, grind =] theorem mem_boundedKurtosisClass_iff {κ : ℝ} {μ : ProbabilityMeasure ℝ} :
    μ ∈ boundedKurtosisClass κ ↔ MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) ∧
      ∫ x, x ∂(μ : Measure ℝ) = 0 ∧ ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1 ∧
      ∫ x, x ^ 4 ∂(μ : Measure ℝ) ≤ κ := Iff.rfl

/-- The equality-constrained class $\mathcal{C}^{=}(\kappa)$ of Borel probability measures on
$\mathbb{R}$ in $L^4$ with mean $0$, variance $1$, and fourth moment equal to $\kappa$. -/
def boundedKurtosisEqClass (κ : ℝ) : Set (ProbabilityMeasure ℝ) :=
  {μ : ProbabilityMeasure ℝ | MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) ∧
    ∫ x, x ∂(μ : Measure ℝ) = 0 ∧ ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1 ∧
    ∫ x, x ^ 4 ∂(μ : Measure ℝ) = κ}
lemma boundedKurtosisEqClass_def (κ : ℝ) : boundedKurtosisEqClass κ =
    {μ : ProbabilityMeasure ℝ | MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) ∧
      ∫ x, x ∂(μ : Measure ℝ) = 0 ∧ ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1 ∧
      ∫ x, x ^ 4 ∂(μ : Measure ℝ) = κ} := rfl
@[simp, grind =] theorem mem_boundedKurtosisEqClass_iff {κ : ℝ} {μ : ProbabilityMeasure ℝ} :
    μ ∈ boundedKurtosisEqClass κ ↔ MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) ∧
      ∫ x, x ∂(μ : Measure ℝ) = 0 ∧ ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1 ∧
      ∫ x, x ^ 4 ∂(μ : Measure ℝ) = κ := Iff.rfl

/-- Every law in `boundedKurtosisEqClass κ` lies in `boundedKurtosisClass κ`. -/
theorem boundedKurtosisEqClass_subset (κ : ℝ) :
    boundedKurtosisEqClass κ ⊆ boundedKurtosisClass κ :=
  fun _ hμ ↦ ⟨hμ.1, hμ.2.1, hμ.2.2.1, hμ.2.2.2.le⟩

/-- Monotonicity of `boundedKurtosisClass` in $\kappa$. -/
theorem boundedKurtosisClass_mono {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) :
    boundedKurtosisClass κ₁ ⊆ boundedKurtosisClass κ₂ :=
  fun _ hμ ↦ ⟨hμ.1, hμ.2.1, hμ.2.2.1, hμ.2.2.2.trans hκ⟩

private lemma memLp_and_moments_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    (MemLp (id : ℝ → ℝ) 4 (P.map X) ↔ MemLp X 4 P) ∧
      ∫ x, x ∂(P.map X) = ∫ ω, X ω ∂P ∧
      ∫ x, x ^ 2 ∂(P.map X) = ∫ ω, X ω ^ 2 ∂P ∧
      ∫ x, x ^ 4 ∂(P.map X) = ∫ ω, X ω ^ 4 ∂P :=
  ⟨by simpa [Function.id_comp] using memLp_map_measure_iff aestronglyMeasurable_id hX,
    integral_map hX aestronglyMeasurable_id,
    integral_map hX (continuous_pow 2).aestronglyMeasurable,
    integral_map hX (continuous_pow 4).aestronglyMeasurable⟩

/-- Pushforward characterization of `boundedKurtosisClass` for a random variable `X`. -/
theorem map_mem_boundedKurtosisClass_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {κ : ℝ} :
    (P.map X).toProbabilityMeasure ∈ boundedKurtosisClass κ ↔
      MemLp X 4 P ∧ ∫ ω, X ω ∂P = 0 ∧ ∫ ω, X ω ^ 2 ∂P = 1 ∧ ∫ ω, X ω ^ 4 ∂P ≤ κ := by
  rcases memLp_and_moments_map hX with ⟨hLp, h1, h2, h4⟩
  rw [mem_boundedKurtosisClass_iff, Measure.coe_toProbabilityMeasure, hLp, h1, h2, h4]

/-- Pushforward characterization of `boundedKurtosisEqClass` for a random variable `X`. -/
theorem map_mem_boundedKurtosisEqClass_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {κ : ℝ} :
    (P.map X).toProbabilityMeasure ∈ boundedKurtosisEqClass κ ↔
      MemLp X 4 P ∧ ∫ ω, X ω ∂P = 0 ∧ ∫ ω, X ω ^ 2 ∂P = 1 ∧ ∫ ω, X ω ^ 4 ∂P = κ := by
  rcases memLp_and_moments_map hX with ⟨hLp, h1, h2, h4⟩
  rw [mem_boundedKurtosisEqClass_iff, Measure.coe_toProbabilityMeasure, hLp, h1, h2, h4]

/-- Affine standardization `(X - m) / σ` (`0 < σ`) preserves $L^4$ and standardizes moments. -/
theorem standardize_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 4 P) {m σ κ : ℝ} (hσ : 0 < σ)
    (hm : ∫ ω, X ω ∂P = m) (hvar : ∫ ω, (X ω - m) ^ 2 ∂P = σ ^ 2)
    (h4 : ∫ ω, (X ω - m) ^ 4 ∂P ≤ κ * σ ^ 4) :
    MemLp (fun ω ↦ (X ω - m) / σ) 4 P ∧ ∫ ω, (X ω - m) / σ ∂P = 0 ∧
      ∫ ω, ((X ω - m) / σ) ^ 2 ∂P = 1 ∧ ∫ ω, ((X ω - m) / σ) ^ 4 ∂P ≤ κ := by
  have hY_Lp : MemLp (fun ω ↦ (X ω - m) / σ) 4 P := by
    have hsub : MemLp (fun ω ↦ X ω - m) 4 P := by simpa [Pi.sub_def] using hX.sub (memLp_const m)
    simpa [Pi.smul_def, smul_eq_mul, div_eq_inv_mul] using hsub.const_smul σ⁻¹
  refine ⟨hY_Lp, ?_, ?_, ?_⟩
  · rw [integral_div, integral_sub (integrable_of_memLp_four hX) (integrable_const m),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hm, sub_self, zero_div]
  · rw [show (fun ω ↦ ((X ω - m) / σ) ^ 2) = fun ω ↦ (X ω - m) ^ 2 / σ ^ 2 by ext ω; ring,
      integral_div, hvar, div_self (pow_ne_zero 2 hσ.ne')]
  · rw [show (fun ω ↦ ((X ω - m) / σ) ^ 4) = fun ω ↦ (X ω - m) ^ 4 / σ ^ 4 by ext ω; ring,
      integral_div, div_le_iff₀ (pow_pos hσ 4)]; exact h4

/-- The pushforward law of `(X - m) / σ` (`0 < σ`) belongs to `boundedKurtosisClass κ`. -/
theorem standardize_mem_boundedKurtosisClass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 4 P) {m σ κ : ℝ} (hσ : 0 < σ)
    (hm : ∫ ω, X ω ∂P = m) (hvar : ∫ ω, (X ω - m) ^ 2 ∂P = σ ^ 2)
    (h4 : ∫ ω, (X ω - m) ^ 4 ∂P ≤ κ * σ ^ 4) :
    (P.map (fun ω ↦ (X ω - m) / σ)).toProbabilityMeasure ∈ boundedKurtosisClass κ :=
  let hs := standardize_moments hX hσ hm hvar h4
  (map_mem_boundedKurtosisClass_iff hs.1.aemeasurable).mpr hs

/-- Sign reflection `x ↦ -x` preserves membership in `boundedKurtosisClass κ`. -/
theorem map_neg_mem_boundedKurtosisClass {κ : ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ boundedKurtosisClass κ) :
    ((μ : Measure ℝ).map Neg.neg).toProbabilityMeasure ∈ boundedKurtosisClass κ := by
  rw [mem_boundedKurtosisClass_iff] at hμ
  rw [map_mem_boundedKurtosisClass_iff measurable_neg.aemeasurable]
  refine ⟨hμ.1.neg, by rw [integral_neg, hμ.2.1, neg_zero], by simpa [neg_sq] using hμ.2.2.1, ?_⟩
  simpa [show (fun ω : ℝ ↦ (-ω) ^ 4) = fun ω ↦ ω ^ 4 by ext ω; ring] using hμ.2.2.2

/-- Every probability measure in `boundedKurtosisClass κ` has fourth moment at least `1`. -/
theorem one_le_fourthMoment_of_mem_boundedKurtosisClass {κ : ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ boundedKurtosisClass κ) : 1 ≤ ∫ x, x ^ 4 ∂(μ : Measure ℝ) :=
  one_le_integral_pow_four_of_integral_sq_eq_one hμ.1 hμ.2.2.1

/-- For `κ < 1`, `boundedKurtosisClass κ` is empty. -/
theorem boundedKurtosisClass_empty_of_lt_one {κ : ℝ} (hκ : κ < 1) : boundedKurtosisClass κ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro μ hμ
  linarith [one_le_fourthMoment_of_mem_boundedKurtosisClass hμ,
    (mem_boundedKurtosisClass_iff.mp hμ).2.2.2]

/-- For `κ < 1`, `boundedKurtosisEqClass κ` is empty. -/
theorem boundedKurtosisEqClass_empty_of_lt_one {κ : ℝ} (hκ : κ < 1) :
    boundedKurtosisEqClass κ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro μ hμ
  have hmem := boundedKurtosisEqClass_subset κ hμ
  rwa [boundedKurtosisClass_empty_of_lt_one hκ] at hmem

/-- The explicit symmetric Rademacher probability measure placing mass `1 / 2` at `±1`. -/
noncomputable def symmRademacherProb : ProbabilityMeasure ℝ :=
  (cantelliExtremalMeasure 1 1).toProbabilityMeasure
lemma symmRademacherProb_def :
    symmRademacherProb = (cantelliExtremalMeasure 1 1).toProbabilityMeasure := rfl
@[simp, grind =] theorem toMeasure_symmRademacherProb :
    (symmRademacherProb : Measure ℝ) = cantelliExtremalMeasure 1 1 := rfl

/-- Integration against `symmRademacherProb`. -/
theorem integral_symmRademacherProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂(symmRademacherProb : Measure ℝ) = (1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f (-1) := by
  rw [toMeasure_symmRademacherProb, integral_cantelliExtremalMeasure,
    one_sub_coe_cantelliExtremalWeight (by norm_num) (by norm_num),
    coe_cantelliExtremalWeight (by norm_num)]; norm_num

/-- Upper-tail probability of `Set.Ici t` under `symmRademacherProb` for `-1 < t` and `t ≤ 1`. -/
theorem symmRademacherProb_real_Ici_of_lt_le {t : ℝ} (ht0 : -1 < t) (ht1 : t ≤ 1) :
    (symmRademacherProb : Measure ℝ).real (Set.Ici t) = 1 / 2 := by
  rw [toMeasure_symmRademacherProb, cantelliExtremalMeasure_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ measurableSet_Ici ht1
      (by simp only [Set.mem_Ici, not_le]; linarith),
    coe_cantelliExtremalWeight (by norm_num)]; norm_num

/-- Upper-tail probability of `Set.Ici t` under `symmRademacherProb` for `1 < t`. -/
theorem symmRademacherProb_real_Ici_of_one_lt {t : ℝ} (ht : 1 < t) :
    (symmRademacherProb : Measure ℝ).real (Set.Ici t) = 0 := by
  rw [toMeasure_symmRademacherProb, cantelliExtremalMeasure_def]
  exact bernoulliMeasure_real_apply_of_notMem_of_notMem _ measurableSet_Ici (by simp [ht])
    (by simp only [Set.mem_Ici, not_le]; linarith)

/-- Upper-tail probability of `Set.Ici t` under `symmRademacherProb` for `t ≤ -1`. -/
theorem symmRademacherProb_real_Ici_of_le_neg_one {t : ℝ} (ht : t ≤ -1) :
    (symmRademacherProb : Measure ℝ).real (Set.Ici t) = 1 := by
  rw [toMeasure_symmRademacherProb, cantelliExtremalMeasure_def]
  exact bernoulliMeasure_real_apply_of_mem_of_mem _ measurableSet_Ici
    (by simp only [Set.mem_Ici]; linarith) (by simp only [Set.mem_Ici]; linarith)

/-- Two-sided tail probability `{x | t ≤ |x|}` under `symmRademacherProb` for `t ≤ 1`. -/
theorem symmRademacherProb_real_abs_ge_of_le_one {t : ℝ} (ht : t ≤ 1) :
    (symmRademacherProb : Measure ℝ).real {x : ℝ | t ≤ |x|} = 1 := by
  rw [toMeasure_symmRademacherProb, cantelliExtremalMeasure_def]
  exact bernoulliMeasure_real_apply_of_mem_of_mem _
    (measurableSet_le measurable_const continuous_abs.measurable) (by simp [ht])
    (by simp only [Set.mem_ofPred_eq]; norm_num; exact ht)

/-- Two-sided tail probability `{x | t ≤ |x|}` under `symmRademacherProb` for `1 < t`. -/
theorem symmRademacherProb_real_abs_ge_of_one_lt {t : ℝ} (ht : 1 < t) :
    (symmRademacherProb : Measure ℝ).real {x : ℝ | t ≤ |x|} = 0 := by
  rw [toMeasure_symmRademacherProb, cantelliExtremalMeasure_def]
  exact bernoulliMeasure_real_apply_of_notMem_of_notMem _
    (measurableSet_le measurable_const continuous_abs.measurable) (by simp [ht])
    (by simp only [Set.mem_ofPred_eq, not_le]; norm_num; exact ht)

private lemma memLp_id_cantelliExtremalMeasure_four (t : ℝ) :
    MemLp (id : ℝ → ℝ) 4 (cantelliExtremalMeasure 1 t) := by
  rw [cantelliExtremalMeasure_def, bernoulliMeasure_def]
  exact ((memLp_dirac (by simp)).smul_measure_nnreal).add_measure
    ((memLp_dirac (by simp)).smul_measure_nnreal)

/-- The symmetric Rademacher probability measure belongs to `boundedKurtosisEqClass 1`. -/
theorem symmRademacherProb_mem_boundedKurtosisEqClass_one :
    symmRademacherProb ∈ boundedKurtosisEqClass 1 := by
  rw [mem_boundedKurtosisEqClass_iff, toMeasure_symmRademacherProb]
  refine ⟨memLp_id_cantelliExtremalMeasure_four 1,
    integral_id_cantelliExtremalMeasure (by norm_num) (by norm_num), ?_, ?_⟩
  · have hv := variance_id_cantelliExtremalMeasure (v := 1) (t := 1) (by norm_num) (by norm_num)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa [integral_id_cantelliExtremalMeasure (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1)] using hv
  · rw [← toMeasure_symmRademacherProb, integral_symmRademacherProb]; norm_num

/-- For `1 ≤ κ`, `symmRademacherProb` belongs to `boundedKurtosisClass κ`. -/
theorem symmRademacherProb_mem_boundedKurtosisClass {κ : ℝ} (hκ : 1 ≤ κ) :
    symmRademacherProb ∈ boundedKurtosisClass κ :=
  boundedKurtosisClass_mono hκ (boundedKurtosisEqClass_subset 1
    symmRademacherProb_mem_boundedKurtosisEqClass_one)

/-- For `1 ≤ κ`, `boundedKurtosisClass κ` is nonempty. -/
theorem boundedKurtosisClass_nonempty {κ : ℝ} (hκ : 1 ≤ κ) : (boundedKurtosisClass κ).Nonempty :=
  ⟨symmRademacherProb, symmRademacherProb_mem_boundedKurtosisClass hκ⟩

end BoundedKurtosisClass

/-! ### Worst-case tail probabilities -/

section TailSup

/-- Worst-case one-sided tail probability `V₁(t, κ) = sup_{μ ∈ C(κ)} μ([t, ∞))`. -/
noncomputable def tailSupOne (t κ : ℝ) : ℝ :=
  sSup {p : ℝ | ∃ μ ∈ boundedKurtosisClass κ, p = (μ : Measure ℝ).real (Set.Ici t)}
lemma tailSupOne_def (t κ : ℝ) : tailSupOne t κ =
    sSup {p : ℝ | ∃ μ ∈ boundedKurtosisClass κ, p = (μ : Measure ℝ).real (Set.Ici t)} := rfl

/-- Worst-case two-sided tail probability `V₂(t, κ) = sup_{μ ∈ C(κ)} μ({x | t ≤ |x|})`. -/
noncomputable def tailSupTwo (t κ : ℝ) : ℝ :=
  sSup {p : ℝ | ∃ μ ∈ boundedKurtosisClass κ, p = (μ : Measure ℝ).real {x : ℝ | t ≤ |x|}}
lemma tailSupTwo_def (t κ : ℝ) : tailSupTwo t κ =
    sSup {p : ℝ | ∃ μ ∈ boundedKurtosisClass κ, p = (μ : Measure ℝ).real {x : ℝ | t ≤ |x|}} := rfl

/-- Worst-case one-sided tail probability over the equality-constrained class `C^{=}(κ)`. -/
noncomputable def tailSupOneEq (t κ : ℝ) : ℝ :=
  sSup {p : ℝ | ∃ μ ∈ boundedKurtosisEqClass κ, p = (μ : Measure ℝ).real (Set.Ici t)}
lemma tailSupOneEq_def (t κ : ℝ) : tailSupOneEq t κ =
    sSup {p : ℝ | ∃ μ ∈ boundedKurtosisEqClass κ, p = (μ : Measure ℝ).real (Set.Ici t)} := rfl

private lemma bddAbove_measureReal_set (C : Set (ProbabilityMeasure ℝ)) (S : Set ℝ) :
    BddAbove {p : ℝ | ∃ μ ∈ C, p = (μ : Measure ℝ).real S} :=
  ⟨1, by rintro p ⟨μ, _, rfl⟩; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
private lemma le_tailSup_set {C : Set (ProbabilityMeasure ℝ)} {S : Set ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ C) :
    (μ : Measure ℝ).real S ≤ sSup {p : ℝ | ∃ ν ∈ C, p = (ν : Measure ℝ).real S} :=
  le_csSup (bddAbove_measureReal_set C S) ⟨μ, hμ, rfl⟩
private lemma tailSup_set_le_of_forall {C : Set (ProbabilityMeasure ℝ)} {S : Set ℝ} {b : ℝ}
    (hC : C.Nonempty) (hb : ∀ μ ∈ C, (μ : Measure ℝ).real S ≤ b) :
    sSup {p : ℝ | ∃ μ ∈ C, p = (μ : Measure ℝ).real S} ≤ b := by
  rcases hC with ⟨μ₀, hμ₀⟩
  exact csSup_le ⟨_, μ₀, hμ₀, rfl⟩ (by rintro p ⟨μ, hμ, rfl⟩; exact hb μ hμ)
private lemma tailSup_set_nonneg (C : Set (ProbabilityMeasure ℝ)) (S : Set ℝ) :
    0 ≤ sSup {p : ℝ | ∃ μ ∈ C, p = (μ : Measure ℝ).real S} :=
  Real.sSup_nonneg (by rintro p ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg)
private lemma tailSup_set_le_one (C : Set (ProbabilityMeasure ℝ)) (S : Set ℝ) :
    sSup {p : ℝ | ∃ μ ∈ C, p = (μ : Measure ℝ).real S} ≤ 1 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro p ⟨μ, _, rfl⟩; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
private lemma tailSup_set_mono {C₁ C₂ : Set (ProbabilityMeasure ℝ)} {S₁ S₂ : Set ℝ}
    (hC : C₁ ⊆ C₂) (hS : S₁ ⊆ S₂) :
    sSup {p : ℝ | ∃ μ ∈ C₁, p = (μ : Measure ℝ).real S₁} ≤
      sSup {p : ℝ | ∃ μ ∈ C₂, p = (μ : Measure ℝ).real S₂} := by
  by_cases hne : C₁.Nonempty
  · exact tailSup_set_le_of_forall hne fun μ hμ ↦
      (measureReal_mono hS).trans (le_tailSup_set (hC hμ))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [show {p : ℝ | ∃ μ ∈ C₁, p = (μ : Measure ℝ).real S₁} = ∅ by ext p; simp [hne],
      Real.sSup_empty]
    exact tailSup_set_nonneg C₂ S₂

/-- The set defining `tailSupOne t κ` is bounded above by `1`. -/
theorem bddAbove_tailSupOne (t κ : ℝ) : BddAbove
    {p : ℝ | ∃ μ ∈ boundedKurtosisClass κ, p = (μ : Measure ℝ).real (Set.Ici t)} :=
  bddAbove_measureReal_set _ _
/-- For `1 ≤ κ`, the set defining `tailSupOne t κ` is nonempty. -/
theorem nonempty_tailSupOne (t : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) :
    {p : ℝ | ∃ μ ∈ boundedKurtosisClass κ, p = (μ : Measure ℝ).real (Set.Ici t)}.Nonempty :=
  ⟨_, symmRademacherProb, symmRademacherProb_mem_boundedKurtosisClass hκ, rfl⟩
/-- Every measure in `boundedKurtosisClass κ` has upper tail at most `tailSupOne t κ`. -/
theorem measureReal_Ici_le_tailSupOne {t κ : ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ boundedKurtosisClass κ) : (μ : Measure ℝ).real (Set.Ici t) ≤ tailSupOne t κ :=
  le_tailSup_set hμ
/-- Upper-bound introduction rule for `tailSupOne t κ` when `1 ≤ κ`. -/
theorem tailSupOne_le_of_forall {t κ b : ℝ} (hκ : 1 ≤ κ) (hb : ∀ μ ∈ boundedKurtosisClass κ,
    (μ : Measure ℝ).real (Set.Ici t) ≤ b) : tailSupOne t κ ≤ b :=
  tailSup_set_le_of_forall (boundedKurtosisClass_nonempty hκ) hb
/-- `tailSupOne t κ` is nonnegative. -/
theorem tailSupOne_nonneg (t κ : ℝ) : 0 ≤ tailSupOne t κ := tailSup_set_nonneg _ _
/-- `tailSupOne t κ` is at most `1`. -/
theorem tailSupOne_le_one (t κ : ℝ) : tailSupOne t κ ≤ 1 := tailSup_set_le_one _ _
/-- `tailSupOne` is antitone in the threshold `t`. -/
theorem tailSupOne_antitone_left {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (κ : ℝ) :
    tailSupOne t₂ κ ≤ tailSupOne t₁ κ := tailSup_set_mono Subset.rfl (Set.Ici_subset_Ici.mpr ht)
/-- `tailSupOne` is monotone in the kurtosis bound `κ`. -/
theorem tailSupOne_mono_right (t : ℝ) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) :
    tailSupOne t κ₁ ≤ tailSupOne t κ₂ := tailSup_set_mono (boundedKurtosisClass_mono hκ) Subset.rfl

/-- The set defining `tailSupTwo t κ` is bounded above by `1`. -/
theorem bddAbove_tailSupTwo (t κ : ℝ) : BddAbove
    {p : ℝ | ∃ μ ∈ boundedKurtosisClass κ, p = (μ : Measure ℝ).real {x : ℝ | t ≤ |x|}} :=
  bddAbove_measureReal_set _ _
/-- For `1 ≤ κ`, the set defining `tailSupTwo t κ` is nonempty. -/
theorem nonempty_tailSupTwo (t : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) : {p : ℝ | ∃ μ ∈ boundedKurtosisClass κ,
    p = (μ : Measure ℝ).real {x : ℝ | t ≤ |x|}}.Nonempty :=
  ⟨_, symmRademacherProb, symmRademacherProb_mem_boundedKurtosisClass hκ, rfl⟩
/-- Every measure in `boundedKurtosisClass κ` has two-sided tail at most `tailSupTwo t κ`. -/
theorem measureReal_abs_ge_le_tailSupTwo {t κ : ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ boundedKurtosisClass κ) : (μ : Measure ℝ).real {x : ℝ | t ≤ |x|} ≤ tailSupTwo t κ :=
  le_tailSup_set hμ
/-- Upper-bound introduction rule for `tailSupTwo t κ` when `1 ≤ κ`. -/
theorem tailSupTwo_le_of_forall {t κ b : ℝ} (hκ : 1 ≤ κ) (hb : ∀ μ ∈ boundedKurtosisClass κ,
    (μ : Measure ℝ).real {x : ℝ | t ≤ |x|} ≤ b) : tailSupTwo t κ ≤ b :=
  tailSup_set_le_of_forall (boundedKurtosisClass_nonempty hκ) hb
/-- `tailSupTwo t κ` is nonnegative. -/
theorem tailSupTwo_nonneg (t κ : ℝ) : 0 ≤ tailSupTwo t κ := tailSup_set_nonneg _ _
/-- `tailSupTwo t κ` is at most `1`. -/
theorem tailSupTwo_le_one (t κ : ℝ) : tailSupTwo t κ ≤ 1 := tailSup_set_le_one _ _
/-- `tailSupTwo` is antitone in the threshold `t`. -/
theorem tailSupTwo_antitone_left {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (κ : ℝ) :
    tailSupTwo t₂ κ ≤ tailSupTwo t₁ κ := tailSup_set_mono Subset.rfl fun _ hx ↦ ht.trans hx
/-- `tailSupTwo` is monotone in the kurtosis bound `κ`. -/
theorem tailSupTwo_mono_right (t : ℝ) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) :
    tailSupTwo t κ₁ ≤ tailSupTwo t κ₂ := tailSup_set_mono (boundedKurtosisClass_mono hκ) Subset.rfl
/-- `tailSupOne t κ ≤ tailSupTwo t κ`. -/
theorem tailSupOne_le_tailSupTwo (t κ : ℝ) : tailSupOne t κ ≤ tailSupTwo t κ :=
  tailSup_set_mono Subset.rfl fun _ hx ↦ hx.trans (le_abs_self _)

/-- The set defining `tailSupOneEq t κ` is bounded above by `1`. -/
theorem bddAbove_tailSupOneEq (t κ : ℝ) : BddAbove
    {p : ℝ | ∃ μ ∈ boundedKurtosisEqClass κ, p = (μ : Measure ℝ).real (Set.Ici t)} :=
  bddAbove_measureReal_set _ _
/-- Every measure in `boundedKurtosisEqClass κ` has upper tail at most `tailSupOneEq t κ`. -/
theorem measureReal_Ici_le_tailSupOneEq {t κ : ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ boundedKurtosisEqClass κ) : (μ : Measure ℝ).real (Set.Ici t) ≤ tailSupOneEq t κ :=
  le_tailSup_set hμ
/-- `tailSupOneEq t κ` is nonnegative. -/
theorem tailSupOneEq_nonneg (t κ : ℝ) : 0 ≤ tailSupOneEq t κ := tailSup_set_nonneg _ _
/-- `tailSupOneEq t κ` is at most `1`. -/
theorem tailSupOneEq_le_one (t κ : ℝ) : tailSupOneEq t κ ≤ 1 := tailSup_set_le_one _ _
/-- `tailSupOneEq` is antitone in the threshold `t`. -/
theorem tailSupOneEq_antitone_left {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (κ : ℝ) :
    tailSupOneEq t₂ κ ≤ tailSupOneEq t₁ κ := tailSup_set_mono Subset.rfl (Set.Ici_subset_Ici.mpr ht)
/-- `tailSupOneEq t κ` is bounded above by `tailSupOne t κ`. -/
theorem tailSupOneEq_le_tailSupOne (t κ : ℝ) : tailSupOneEq t κ ≤ tailSupOne t κ :=
  tailSup_set_mono (boundedKurtosisEqClass_subset κ) Subset.rfl

end TailSup

/-! ### Boundary curves, structural constants, and the tongue equivalence -/

section BoundaryCurves

/-- Left tongue boundary $b(\kappa) = (\sqrt{\kappa + 3} - \sqrt{\kappa - 1}) / 2$. -/
noncomputable def tongueLeft (κ : ℝ) : ℝ := (Real.sqrt (κ + 3) - Real.sqrt (κ - 1)) / 2
lemma tongueLeft_def (κ : ℝ) : tongueLeft κ = (Real.sqrt (κ + 3) - Real.sqrt (κ - 1)) / 2 := rfl

/-- Right tongue boundary $c(\kappa) = (\sqrt{\kappa + 3} + \sqrt{\kappa - 1}) / 2$. -/
noncomputable def tongueRight (κ : ℝ) : ℝ := (Real.sqrt (κ + 3) + Real.sqrt (κ - 1)) / 2
lemma tongueRight_def (κ : ℝ) : tongueRight κ = (Real.sqrt (κ + 3) + Real.sqrt (κ - 1)) / 2 := rfl

/-- Cantelli fourth-moment curve $\kappa_{\mathrm{c}}(t) = t^2 - 1 + 1 / t^2$. -/
noncomputable def cantelliKurtosis (t : ℝ) : ℝ := t ^ 2 - 1 + 1 / t ^ 2
lemma cantelliKurtosis_def (t : ℝ) : cantelliKurtosis t = t ^ 2 - 1 + 1 / t ^ 2 := rfl

/-- Upper kurtosis endpoint $\kappa^* = 3 / 2$ of the plateau regime. -/
noncomputable def plateauKappaMax : ℝ := 3 / 2
lemma plateauKappaMax_def : plateauKappaMax = 3 / 2 := rfl

/-- Critical kurtosis $\kappa^{**} = (3\sqrt{3} - 3) / 2$ where the plateau hits $t = 0$. -/
noncomputable def endpointKappaStar : ℝ := (3 * Real.sqrt 3 - 3) / 2
lemma endpointKappaStar_def : endpointKappaStar = (3 * Real.sqrt 3 - 3) / 2 := rfl

/-- Lower boundary $\tau(\kappa) = \sqrt{u(s + u)} - b(\kappa)$ of the plateau window. -/
noncomputable def plateauLeft (κ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (κ - 1) * (Real.sqrt (κ + 3) + Real.sqrt (κ - 1))) - tongueLeft κ
lemma plateauLeft_def (κ : ℝ) : plateauLeft κ =
    Real.sqrt (Real.sqrt (κ - 1) * (Real.sqrt (κ + 3) + Real.sqrt (κ - 1))) - tongueLeft κ := rfl

/-- Regime II tail formula $(\kappa - 1) / ((t^2 - 1)^2 + \kappa - 1)$. -/
noncomputable def regimeTwoValue (t κ : ℝ) : ℝ := (κ - 1) / ((t ^ 2 - 1) ^ 2 + (κ - 1))
lemma regimeTwoValue_def (t κ : ℝ) :
    regimeTwoValue t κ = (κ - 1) / ((t ^ 2 - 1) ^ 2 + (κ - 1)) := rfl

/-- Regime IIIa plateau value $(1 + \sqrt{(\kappa - 1) / (\kappa + 3)}) / 2$. -/
noncomputable def plateauValue (κ : ℝ) : ℝ := (1 + Real.sqrt ((κ - 1) / (κ + 3))) / 2
lemma plateauValue_def (κ : ℝ) :
    plateauValue κ = (1 + Real.sqrt ((κ - 1) / (κ + 3))) / 2 := rfl

/-- Endpoint $t = 0$ tail value $1 - (2\sqrt{3} - 3) / \kappa$. -/
noncomputable def endpointValue (κ : ℝ) : ℝ := 1 - (2 * Real.sqrt 3 - 3) / κ
lemma endpointValue_def (κ : ℝ) : endpointValue κ = 1 - (2 * Real.sqrt 3 - 3) / κ := rfl

private lemma sqrt_pair_sq {κ : ℝ} (hκ : 1 ≤ κ) :
    Real.sqrt (κ + 3) ^ 2 = κ + 3 ∧ Real.sqrt (κ - 1) ^ 2 = κ - 1 :=
  ⟨Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)⟩

/-- Reciprocal identity $b(\kappa) c(\kappa) = 1$ for $1 \le \kappa$. -/
theorem tongueLeft_mul_tongueRight {κ : ℝ} (hκ : 1 ≤ κ) : tongueLeft κ * tongueRight κ = 1 := by
  rcases sqrt_pair_sq hκ with ⟨hs2, hu2⟩; rw [tongueLeft_def, tongueRight_def]; nlinarith

/-- For $1 \le \kappa$, $1 \le c(\kappa)$. -/
theorem one_le_tongueRight {κ : ℝ} (hκ : 1 ≤ κ) : 1 ≤ tongueRight κ := by
  rw [tongueRight_def]
  have hs : 2 ≤ Real.sqrt (κ + 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  linarith [Real.sqrt_nonneg (κ - 1)]

/-- For $1 < \kappa$, $1 < c(\kappa)$. -/
theorem one_lt_tongueRight_of_one_lt {κ : ℝ} (hκ : 1 < κ) : 1 < tongueRight κ := by
  rw [tongueRight_def]
  have hs : 2 < Real.sqrt (κ + 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  linarith [Real.sqrt_pos.mpr (by linarith : 0 < κ - 1)]

/-- For $1 \le \kappa$, $0 < b(\kappa)$. -/
theorem tongueLeft_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < tongueLeft κ := by
  have := tongueLeft_mul_tongueRight hκ; have := one_le_tongueRight hκ; nlinarith

/-- For $1 \le \kappa$, $b(\kappa) \le 1$. -/
theorem tongueLeft_le_one {κ : ℝ} (hκ : 1 ≤ κ) : tongueLeft κ ≤ 1 := by
  have := tongueLeft_mul_tongueRight hκ; have := one_le_tongueRight hκ
  have := tongueLeft_pos hκ; nlinarith

/-- For $1 < \kappa$, $b(\kappa) < 1$. -/
theorem tongueLeft_lt_one_of_one_lt {κ : ℝ} (hκ : 1 < κ) : tongueLeft κ < 1 := by
  have := tongueLeft_mul_tongueRight hκ.le; have := one_lt_tongueRight_of_one_lt hκ
  have := tongueLeft_pos hκ.le; nlinarith

/-- For $1 \le \kappa$, $b(\kappa) \le c(\kappa)$. -/
theorem tongueLeft_le_tongueRight {κ : ℝ} (hκ : 1 ≤ κ) : tongueLeft κ ≤ tongueRight κ :=
  (tongueLeft_le_one hκ).trans (one_le_tongueRight hκ)

/-- Sum identity $b(\kappa) + c(\kappa) = \sqrt{\kappa + 3}$. -/
theorem tongueLeft_add_tongueRight (κ : ℝ) : tongueLeft κ + tongueRight κ = Real.sqrt (κ + 3) := by
  rw [tongueLeft_def, tongueRight_def]; ring

/-- Difference identity $c(\kappa) - b(\kappa) = \sqrt{\kappa - 1}$. -/
theorem tongueRight_sub_tongueLeft (κ : ℝ) : tongueRight κ - tongueLeft κ = Real.sqrt (κ - 1) := by
  rw [tongueLeft_def, tongueRight_def]; ring

/-- Sum-of-squares identity $b(\kappa)^2 + c(\kappa)^2 = \kappa + 1$ for $1 \le \kappa$. -/
theorem tongueLeft_sq_add_tongueRight_sq {κ : ℝ} (hκ : 1 ≤ κ) :
    tongueLeft κ ^ 2 + tongueRight κ ^ 2 = κ + 1 := by
  rcases sqrt_pair_sq hκ with ⟨hs2, hu2⟩; rw [tongueLeft_def, tongueRight_def]; nlinarith

private lemma tongueRight_sq_eq {κ : ℝ} (hκ : 1 ≤ κ) :
    tongueRight κ ^ 2 = (κ + 1 + Real.sqrt (κ + 3) * Real.sqrt (κ - 1)) / 2 := by
  rcases sqrt_pair_sq hκ with ⟨hs2, hu2⟩; rw [tongueRight_def]; nlinarith

/-- For $1 \le \kappa$, $\kappa \le c(\kappa)^2$. -/
theorem tongueRight_sq_ge_kappa {κ : ℝ} (hκ : 1 ≤ κ) : κ ≤ tongueRight κ ^ 2 := by
  rcases sqrt_pair_sq hκ with ⟨hs2, hu2⟩
  have hsq : (κ - 1) ^ 2 ≤ (Real.sqrt (κ + 3) * Real.sqrt (κ - 1)) ^ 2 := by
    rw [mul_pow, hs2, hu2]; nlinarith
  have hprod : κ - 1 ≤ Real.sqrt (κ + 3) * Real.sqrt (κ - 1) := by
    nlinarith [show 0 ≤ Real.sqrt (κ + 3) * Real.sqrt (κ - 1) by positivity]
  linarith [tongueRight_sq_eq hκ]

/-- For $1 < \kappa$, $\kappa < c(\kappa)^2$. -/
theorem tongueRight_sq_gt_kappa_of_one_lt {κ : ℝ} (hκ : 1 < κ) : κ < tongueRight κ ^ 2 := by
  rcases sqrt_pair_sq hκ.le with ⟨hs2, hu2⟩
  have hsq : (κ - 1) ^ 2 < (Real.sqrt (κ + 3) * Real.sqrt (κ - 1)) ^ 2 := by
    rw [mul_pow, hs2, hu2]; nlinarith
  have hprod : κ - 1 < Real.sqrt (κ + 3) * Real.sqrt (κ - 1) := by
    nlinarith [show 0 ≤ Real.sqrt (κ + 3) * Real.sqrt (κ - 1) by positivity]
  linarith [tongueRight_sq_eq hκ.le]

/-- **The tongue equivalence**: for $0 < t$ and $1 \le \kappa$,
$\kappa_{\mathrm{c}}(t) \le \kappa \iff b(\kappa) \le t \le c(\kappa)$. -/
theorem tongue_equiv {t κ : ℝ} (ht : 0 < t) (hκ : 1 ≤ κ) :
    cantelliKurtosis t ≤ κ ↔ tongueLeft κ ≤ t ∧ t ≤ tongueRight κ := by
  set b := tongueLeft κ; set c := tongueRight κ
  have hb := tongueLeft_pos hκ; have hc := lt_of_lt_of_le zero_lt_one (one_le_tongueRight hκ)
  have hquart : cantelliKurtosis t ≤ κ ↔ t ^ 4 - (κ + 1) * t ^ 2 + 1 ≤ 0 := by
    rw [cantelliKurtosis_def]; constructor
    · intro h; have := mul_le_mul_of_nonneg_right h (sq_nonneg t)
      have : (t ^ 2 - 1 + 1 / t ^ 2) * t ^ 2 = t ^ 4 - t ^ 2 + 1 := by field_simp [ht.ne']
      linarith
    · intro h; have := div_nonpos_of_nonpos_of_nonneg h (sq_nonneg t)
      have : (t ^ 4 - (κ + 1) * t ^ 2 + 1) / t ^ 2 = t ^ 2 - 1 + 1 / t ^ 2 - κ := by
        field_simp [ht.ne']; ring
      linarith
  have hfac : t ^ 4 - (κ + 1) * t ^ 2 + 1 = ((t - b) * (t - c)) * ((t + b) * (t + c)) := by
    have hbc := tongueLeft_mul_tongueRight hκ; have hsum := tongueLeft_sq_add_tongueRight_sq hκ
    calc t ^ 4 - (κ + 1) * t ^ 2 + 1 = t ^ 4 - (b ^ 2 + c ^ 2) * t ^ 2 + (b * c) ^ 2 := by
          rw [hsum, hbc, one_pow]
      _ = ((t - b) * (t - c)) * ((t + b) * (t + c)) := by ring
  have hpos : 0 < (t + b) * (t + c) := mul_pos (by linarith) (by linarith)
  rw [hquart, hfac, mul_nonpos_iff]; constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · exfalso; linarith
    · by_contra hnot; rw [not_and_or] at hnot
      rcases hnot with hlt | hgt <;> nlinarith [tongueLeft_le_tongueRight hκ]
  · exact fun ⟨hbt, htc⟩ ↦
      Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbt) (sub_nonpos.mpr htc), hpos.le⟩

/-- $\kappa_{\mathrm{c}}(b(\kappa)) = \kappa$ for $1 \le \kappa$. -/
theorem cantelliKurtosis_tongueLeft {κ : ℝ} (hκ : 1 ≤ κ) : cantelliKurtosis (tongueLeft κ) = κ := by
  have hinv : 1 / tongueLeft κ ^ 2 = tongueRight κ ^ 2 := by
    field_simp [(tongueLeft_pos hκ).ne']; rw [← mul_pow, tongueLeft_mul_tongueRight hκ, one_pow]
  rw [cantelliKurtosis_def, hinv]; linarith [tongueLeft_sq_add_tongueRight_sq hκ]

/-- $\kappa_{\mathrm{c}}(c(\kappa)) = \kappa$ for $1 \le \kappa$. -/
theorem cantelliKurtosis_tongueRight {κ : ℝ} (hκ : 1 ≤ κ) :
    cantelliKurtosis (tongueRight κ) = κ := by
  have hc : tongueRight κ ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_tongueRight hκ)).ne'
  have hinv : 1 / tongueRight κ ^ 2 = tongueLeft κ ^ 2 := by
    field_simp [hc]; rw [← mul_pow, mul_comm, tongueLeft_mul_tongueRight hκ, one_pow]
  rw [cantelliKurtosis_def, hinv]; linarith [tongueLeft_sq_add_tongueRight_sq hκ]

/-- For $0 < t$, `cantelliExtremalMeasure 1 t` lies in
`boundedKurtosisEqClass (cantelliKurtosis t)`. -/
theorem cantelliExtremalMeasure_mem_boundedKurtosisEqClass {t : ℝ} (ht : 0 < t) :
    (cantelliExtremalMeasure 1 t).toProbabilityMeasure ∈
      boundedKurtosisEqClass (cantelliKurtosis t) := by
  rw [mem_boundedKurtosisEqClass_iff, Measure.coe_toProbabilityMeasure]
  refine ⟨memLp_id_cantelliExtremalMeasure_four t,
    integral_id_cantelliExtremalMeasure (by norm_num) ht, ?_, ?_⟩
  · have hv := variance_id_cantelliExtremalMeasure (v := 1) (t := t) (by norm_num) ht
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa [integral_id_cantelliExtremalMeasure (by norm_num : (0 : ℝ) ≤ 1) ht] using hv
  · rw [integral_cantelliExtremalMeasure, one_sub_coe_cantelliExtremalWeight (by norm_num) ht,
      coe_cantelliExtremalWeight (by norm_num), cantelliKurtosis_def]
    simp only [smul_eq_mul]; have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
    field_simp [ht.ne', hden.ne']; ring

/-- For $1 \le \kappa$, `boundedKurtosisEqClass κ` is nonempty. -/
theorem boundedKurtosisEqClass_nonempty {κ : ℝ} (hκ : 1 ≤ κ) :
    (boundedKurtosisEqClass κ).Nonempty := by
  refine ⟨(cantelliExtremalMeasure 1 (tongueRight κ)).toProbabilityMeasure, ?_⟩
  have h := cantelliExtremalMeasure_mem_boundedKurtosisEqClass
    (lt_of_lt_of_le zero_lt_one (one_le_tongueRight hκ))
  rwa [cantelliKurtosis_tongueRight hκ] at h

/-- For `1 ≤ κ`, the set defining `tailSupOneEq t κ` is nonempty. -/
theorem nonempty_tailSupOneEq (t : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) :
    {p : ℝ | ∃ μ ∈ boundedKurtosisEqClass κ, p = (μ : Measure ℝ).real (Set.Ici t)}.Nonempty :=
  let ⟨μ, hμ⟩ := boundedKurtosisEqClass_nonempty hκ; ⟨_, μ, hμ, rfl⟩

/-- Upper-bound introduction rule for `tailSupOneEq t κ` when `1 ≤ κ`. -/
theorem tailSupOneEq_le_of_forall {t κ b : ℝ} (hκ : 1 ≤ κ) (hb : ∀ μ ∈ boundedKurtosisEqClass κ,
    (μ : Measure ℝ).real (Set.Ici t) ≤ b) : tailSupOneEq t κ ≤ b :=
  tailSup_set_le_of_forall (boundedKurtosisEqClass_nonempty hκ) hb

/-- For $t \ne 0$, $1 \le \kappa_{\mathrm{c}}(t)$. -/
theorem one_le_cantelliKurtosis {t : ℝ} (ht : t ≠ 0) : 1 ≤ cantelliKurtosis t := by
  rw [cantelliKurtosis_def]
  have : t ^ 2 - 1 + 1 / t ^ 2 - 1 = (t - 1 / t) ^ 2 := by field_simp [ht]; ring
  linarith [sq_nonneg (t - 1 / t)]

/-- For $0 < t$ with $t \ne 1$, $1 < \kappa_{\mathrm{c}}(t)$. -/
theorem one_lt_cantelliKurtosis_of_ne_one {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    1 < cantelliKurtosis t := by
  rw [cantelliKurtosis_def]
  have : t ^ 2 - 1 + 1 / t ^ 2 - 1 = (t - 1 / t) ^ 2 := by field_simp [ht.ne']; ring
  have hne : t - 1 / t ≠ 0 := fun h0 ↦ by
    have hmul : (t - 1 / t) * t = 0 := by rw [h0, zero_mul]
    field_simp [ht.ne'] at hmul
    rcases mul_eq_zero.mp (show (t - 1) * (t + 1) = 0 by linarith) with h | h
    · exact ht1 (sub_eq_zero.mp h)
    · linarith
  linarith [sq_pos_of_ne_zero hne]

/-- For $1 \le \kappa$, $\tau(\kappa) \le b(\kappa) \iff \kappa \le \kappa^* = 3 / 2$. -/
theorem plateauLeft_le_tongueLeft_iff {κ : ℝ} (hκ : 1 ≤ κ) :
    plateauLeft κ ≤ tongueLeft κ ↔ κ ≤ plateauKappaMax := by
  rcases sqrt_pair_sq hκ with ⟨hs2, hu2⟩
  set u := Real.sqrt (κ - 1); set s := Real.sqrt (κ + 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith); have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have h2b_nn : 0 ≤ s - u := by
    rw [show s - u = 2 * tongueLeft κ by rw [tongueLeft_def]; ring]
    exact mul_nonneg (by norm_num) (tongueLeft_pos hκ).le
  rw [plateauLeft_def, plateauKappaMax_def,
    show Real.sqrt (u * (s + u)) - tongueLeft κ ≤ tongueLeft κ ↔
      Real.sqrt (u * (s + u)) ≤ s - u by rw [tongueLeft_def]; constructor <;> intro h <;> linarith,
    Real.sqrt_le_left h2b_nn]
  have hdiff : (s - u) ^ 2 - u * (s + u) = s * (s - 3 * u) := by ring
  have h2 : u * (s + u) ≤ (s - u) ^ 2 ↔ 3 * u ≤ s :=
    ⟨fun h ↦ by linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s * (s - 3 * u)) hs_pos],
     fun h ↦ by linarith [mul_nonneg hs_pos.le (by linarith : 0 ≤ s - 3 * u)]⟩
  have hsq : 3 * u ≤ s ↔ (3 * u) ^ 2 ≤ s ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (by positivity) h 2, fun h ↦ by nlinarith⟩
  rw [h2, hsq, mul_pow, hu2, hs2]; constructor <;> intro h <;> linarith

/-- Strict positivity $1 < \kappa^{**}$. -/
theorem one_lt_endpointKappaStar : 1 < endpointKappaStar := by
  rw [endpointKappaStar_def]
  have : (5 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- Strict inequality $\kappa^{**} < \kappa^* = 3 / 2$. -/
theorem endpointKappaStar_lt_plateauKappaMax : endpointKappaStar < plateauKappaMax := by
  rw [endpointKappaStar_def, plateauKappaMax_def]
  have : Real.sqrt 3 ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- For $1 \le \kappa$, $\tau(\kappa) \le 0 \iff \kappa \le \kappa^{**}$. -/
theorem plateauLeft_le_zero_iff {κ : ℝ} (hκ : 1 ≤ κ) :
    plateauLeft κ ≤ 0 ↔ κ ≤ endpointKappaStar := by
  rcases sqrt_pair_sq hκ with ⟨hs2, hu2⟩
  set u := Real.sqrt (κ - 1); set s := Real.sqrt (κ + 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith); have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  rw [plateauLeft_def, sub_nonpos, Real.sqrt_le_left (tongueLeft_pos hκ).le]
  have h4 : tongueLeft κ ^ 2 = (s - u) ^ 2 / 4 := by rw [tongueLeft_def]; ring
  rw [show u * (s + u) ≤ tongueLeft κ ^ 2 ↔ 3 * u * s ≤ 2 - u ^ 2 by
    rw [h4]; constructor <;> intro h <;> linarith]
  by_cases hu_big : u ^ 2 ≤ 2
  · have hsq1 : 3 * u * s ≤ 2 - u ^ 2 ↔ (3 * u * s) ^ 2 ≤ (2 - u ^ 2) ^ 2 :=
      ⟨fun h ↦ pow_le_pow_left₀ (by positivity) h 2, fun h ↦ by nlinarith⟩
    have h3s : (3 * Real.sqrt 3) ^ 2 = 27 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hid : (2 - u ^ 2) ^ 2 - (3 * u * s) ^ 2 =
        2 * ((3 * Real.sqrt 3) ^ 2 - (2 * u ^ 2 + 5) ^ 2) := by
      have hs_rel : s ^ 2 = u ^ 2 + 4 := by linarith
      rw [h3s]; calc (2 - u ^ 2) ^ 2 - (3 * u * s) ^ 2
            = 4 - 4 * u ^ 2 + u ^ 4 - 9 * u ^ 2 * (u ^ 2 + 4) := by rw [← hs_rel]; ring
        _ = 2 * (27 - (2 * u ^ 2 + 5) ^ 2) := by ring
    have hsq2 : (2 * u ^ 2 + 5) ^ 2 ≤ (3 * Real.sqrt 3) ^ 2 ↔ 2 * u ^ 2 + 5 ≤ 3 * Real.sqrt 3 :=
      ⟨fun h ↦ by nlinarith [Real.sqrt_nonneg 3], fun h ↦ pow_le_pow_left₀ (by positivity) h 2⟩
    rw [hsq1, show (3 * u * s) ^ 2 ≤ (2 - u ^ 2) ^ 2 ↔
        (2 * u ^ 2 + 5) ^ 2 ≤ (3 * Real.sqrt 3) ^ 2 by constructor <;> intro h <;> linarith,
      hsq2, hu2, endpointKappaStar_def]; constructor <;> intro h <;> linarith
  · have hnot1 : ¬ (3 * u * s ≤ 2 - u ^ 2) := by
      have : 0 ≤ 3 * u * s := by positivity
      linarith [lt_of_not_ge hu_big]
    have hnot2 : ¬ (κ ≤ endpointKappaStar) := by
      have hlt := endpointKappaStar_lt_plateauKappaMax; rw [plateauKappaMax_def] at hlt
      linarith [lt_of_not_ge hu_big]
    simp [hnot1, hnot2]

/-- For $1 \le \kappa$, `plateauValue κ = tongueRight κ / √(κ + 3)`. -/
theorem plateauValue_eq_tongueRight_div {κ : ℝ} (hκ : 1 ≤ κ) :
    plateauValue κ = tongueRight κ / Real.sqrt (κ + 3) := by
  rw [plateauValue_def, tongueRight_def]
  have hs_pos : 0 < Real.sqrt (κ + 3) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.sqrt_div (by linarith)]; field_simp [hs_pos.ne']

/-- Gluing identity at $t = c(\kappa)$ for $1 < \kappa$:
`regimeTwoValue (tongueRight κ) κ = 1 / (1 + tongueRight κ ^ 2)`. -/
theorem regimeTwoValue_at_tongueRight {κ : ℝ} (hκ : 1 < κ) :
    regimeTwoValue (tongueRight κ) κ = 1 / (1 + tongueRight κ ^ 2) := by
  set c := tongueRight κ
  have hc0 : c ≠ 0 := (zero_lt_one.trans (one_lt_tongueRight_of_one_lt hκ)).ne'
  have hkc := cantelliKurtosis_tongueRight hκ.le; rw [cantelliKurtosis_def] at hkc
  have hksub : κ - 1 = (c ^ 2 - 1) ^ 2 / c ^ 2 := by
    rw [show κ - 1 = c ^ 2 - 2 + 1 / c ^ 2 by linarith]; field_simp [hc0]; ring
  have hden : (c ^ 2 - 1) ^ 2 + (κ - 1) ≠ 0 := by linarith [sub_pos.mpr hκ, sq_nonneg (c ^ 2 - 1)]
  have hc2ne : c ^ 2 - 1 ≠ 0 := by have := one_lt_tongueRight_of_one_lt hκ; nlinarith
  have hc1p : 1 + c ^ 2 ≠ 0 := by positivity
  rw [regimeTwoValue_def, hksub]; field_simp [hden, hc0, hc2ne, hc1p]; ring

/-- Gluing identity at $t = b(\kappa)$ for $1 \le \kappa$:
`plateauValue κ = 1 / (1 + tongueLeft κ ^ 2)`. -/
theorem plateauValue_at_tongueLeft {κ : ℝ} (hκ : 1 ≤ κ) :
    plateauValue κ = 1 / (1 + tongueLeft κ ^ 2) := by
  rw [plateauValue_eq_tongueRight_div hκ, ← tongueLeft_add_tongueRight κ]
  have hsum : tongueLeft κ + tongueRight κ ≠ 0 := by
    linarith [tongueLeft_pos hκ, one_le_tongueRight hκ]
  have hden : 1 + tongueLeft κ ^ 2 ≠ 0 := by positivity
  field_simp [hsum, hden]
  calc tongueRight κ * (1 + tongueLeft κ ^ 2)
      = tongueRight κ + (tongueLeft κ * tongueRight κ) * tongueLeft κ := by ring
    _ = tongueLeft κ + tongueRight κ := by rw [tongueLeft_mul_tongueRight hκ]; ring

/-- Value of `endpointValue` at $\kappa = \kappa^{**}$. -/
theorem endpointValue_endpointKappaStar : endpointValue endpointKappaStar = 1 / Real.sqrt 3 := by
  rw [endpointValue_def, endpointKappaStar_def]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add',
    eq_div_iff (by nlinarith : (3 * Real.sqrt 3 - 3) / 2 ≠ 0)]
  have : (1 - 1 / Real.sqrt 3) * ((3 * Real.sqrt 3 - 3) / 2) = 2 * Real.sqrt 3 - 3 := by
    field_simp [hs3_pos.ne']; ring_nf; rw [hs3]; ring
  linarith

/-- Value of `plateauValue` at $\kappa = \kappa^{**}$. -/
theorem plateauValue_endpointKappaStar : plateauValue endpointKappaStar = 1 / Real.sqrt 3 := by
  rw [plateauValue_def, endpointKappaStar_def]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrat : ((3 * Real.sqrt 3 - 3) / 2 - 1) / ((3 * Real.sqrt 3 - 3) / 2 + 3) =
      (2 / Real.sqrt 3 - 1) ^ 2 := by
    rw [div_eq_iff (by nlinarith : (3 * Real.sqrt 3 - 3) / 2 + 3 ≠ 0)]
    field_simp [hs3_pos.ne']; ring_nf; rw [hs3]; ring
  have hnn : 0 ≤ 2 / Real.sqrt 3 - 1 := by
    have : Real.sqrt 3 < 2 := by nlinarith
    rw [sub_nonneg, le_div_iff₀ hs3_pos]; linarith
  rw [hrat, Real.sqrt_sq hnn]; field_simp [hs3_pos.ne']; ring

/-- Gluing identity between `endpointValue` and `plateauValue` at $\kappa = \kappa^{**}$. -/
theorem gluing_endpoint_plateau :
    endpointValue endpointKappaStar = plateauValue endpointKappaStar := by
  rw [endpointValue_endpointKappaStar, plateauValue_endpointKappaStar]

end BoundaryCurves

/-! ### Sum-of-squares certificates, weak duality, and proof degree -/

section Certificates

open Polynomial

/-- A degree-at-most-$4$ sum-of-squares tail certificate for $[t, \infty)$ over
$\mathcal{C}(\kappa)$. -/
@[ext]
structure OneSidedCert (t κ : ℝ) : Type where
  /-- Constant-term multiplier $\lambda_0$. -/
  lam0 : ℝ
  /-- Linear-term multiplier $\lambda_1$. -/
  lam1 : ℝ
  /-- Quadratic-term multiplier $\lambda_2$. -/
  lam2 : ℝ
  /-- Quartic-term multiplier $\lambda_4$. -/
  lam4 : ℝ
  /-- Nonnegativity $\lambda_4 \ge 0$ for $\mathbb{E} X^4 \le \kappa$. -/
  lam4_nonneg : 0 ≤ lam4
  /-- First global square witness polynomial. -/
  g1 : ℝ[X]
  /-- Second global square witness polynomial. -/
  g2 : ℝ[X]
  /-- Degree bound $\deg g_1 \le 2$. -/
  hg1 : g1.natDegree ≤ 2
  /-- Degree bound $\deg g_2 \le 2$. -/
  hg2 : g2.natDegree ≤ 2
  /-- Global sum-of-squares identity witnessing $q \ge 0$ on $\mathbb{R}$. -/
  poly_eq_sq_add_sq : C lam0 + C lam1 * X + C lam2 * X ^ 2 + C lam4 * X ^ 4 = g1 ^ 2 + g2 ^ 2
  /-- Constant-multiplier SOS piece $\sigma_0$ for $q - 1$ on $[t, \infty)$. -/
  sigma0 : ℝ[X]
  /-- Ray-multiplier SOS piece $\sigma_1$ for $q - 1$ on $[t, \infty)$. -/
  sigma1 : ℝ[X]
  /-- Degree-bounded SOS witness for $\sigma_0$ ($\deg \sigma_0 \le 4$). -/
  hsigma0 : Optimization.SumOfSquares.IsUniBoundedSOS 2 sigma0
  /-- Degree-bounded SOS witness for $\sigma_1$ ($\deg \sigma_1 \le 2$). -/
  hsigma1 : Optimization.SumOfSquares.IsUniBoundedSOS 1 sigma1
  /-- Markov–Lukács ray identity witnessing $q \ge 1$ on $[t, \infty)$. -/
  ray_eq : C lam0 + C lam1 * X + C lam2 * X ^ 2 + C lam4 * X ^ 4 - 1 = sigma0 + (X - C t) * sigma1

namespace OneSidedCert

/-- Certificate polynomial $q(x) = \lambda_0 + \lambda_1 x + \lambda_2 x^2 + \lambda_4 x^4$. -/
noncomputable def poly {t κ : ℝ} (c : OneSidedCert t κ) : ℝ[X] :=
  C c.lam0 + C c.lam1 * X + C c.lam2 * X ^ 2 + C c.lam4 * X ^ 4
lemma poly_def {t κ : ℝ} (c : OneSidedCert t κ) :
    c.poly = C c.lam0 + C c.lam1 * X + C c.lam2 * X ^ 2 + C c.lam4 * X ^ 4 := rfl

/-- Dual bound $B = \lambda_0 + \lambda_2 + \lambda_4 \kappa$ certified by `c`. -/
noncomputable def bound {t κ : ℝ} (c : OneSidedCert t κ) : ℝ := c.lam0 + c.lam2 + c.lam4 * κ
lemma bound_def {t κ : ℝ} (c : OneSidedCert t κ) : c.bound = c.lam0 + c.lam2 + c.lam4 * κ := rfl

/-- Certificate degree: $2$ when $\lambda_4 = 0$, and $4$ when $\lambda_4 > 0$. -/
noncomputable def degree {t κ : ℝ} (c : OneSidedCert t κ) : ℕ := if c.lam4 = 0 then 2 else 4
lemma degree_def {t κ : ℝ} (c : OneSidedCert t κ) : c.degree = if c.lam4 = 0 then 2 else 4 := rfl

/-- Every `OneSidedCert` has degree `2` or `4`. -/
theorem degree_eq_two_or_four {t κ : ℝ} (c : OneSidedCert t κ) : c.degree = 2 ∨ c.degree = 4 := by
  rw [degree_def]; split_ifs <;> simp

/-- Pointwise nonnegativity $0 \le q(x)$ on $\mathbb{R}$. -/
theorem eval_nonneg {t κ : ℝ} (c : OneSidedCert t κ) (x : ℝ) : 0 ≤ c.poly.eval x := by
  rw [poly_def, c.poly_eq_sq_add_sq]; simp only [eval_add, eval_pow]; positivity

/-- Pointwise indicator domination $1 \le q(x)$ on $[t, \infty)$. -/
theorem one_le_eval_of_ge {t κ : ℝ} (c : OneSidedCert t κ) {x : ℝ} (hx : t ≤ x) :
    1 ≤ c.poly.eval x := by
  have hev := congrArg (Polynomial.eval x) c.ray_eq; rw [← poly_def] at hev
  simp only [eval_sub, eval_one, eval_add, eval_mul, eval_X, eval_C] at hev
  linarith [c.hsigma0.eval_nonneg x, mul_nonneg (sub_nonneg.mpr hx) (c.hsigma1.eval_nonneg x)]

end OneSidedCert

/-- A degree-at-most-$4$ sum-of-squares tail certificate for $\{|x| \ge t\}$ over
$\mathcal{C}(\kappa)$, using Markov–Lukács decompositions for $q - 1$ and $q(-X) - 1$ on
$[t, \infty)$. -/
@[ext]
structure TwoSidedCert (t κ : ℝ) : Type where
  /-- Constant-term multiplier $\lambda_0$. -/
  lam0 : ℝ
  /-- Linear-term multiplier $\lambda_1$. -/
  lam1 : ℝ
  /-- Quadratic-term multiplier $\lambda_2$. -/
  lam2 : ℝ
  /-- Quartic-term multiplier $\lambda_4$. -/
  lam4 : ℝ
  /-- Nonnegativity $\lambda_4 \ge 0$ matching $\mathbb{E} X^4 \le \kappa$. -/
  lam4_nonneg : 0 ≤ lam4
  /-- First global square witness polynomial. -/
  g1 : ℝ[X]
  /-- Second global square witness polynomial. -/
  g2 : ℝ[X]
  /-- Degree bound $\deg g_1 \le 2$. -/
  hg1 : g1.natDegree ≤ 2
  /-- Degree bound $\deg g_2 \le 2$. -/
  hg2 : g2.natDegree ≤ 2
  /-- Global sum-of-squares identity witnessing $q \ge 0$ on $\mathbb{R}$. -/
  poly_eq_sq_add_sq : C lam0 + C lam1 * X + C lam2 * X ^ 2 + C lam4 * X ^ 4 = g1 ^ 2 + g2 ^ 2
  /-- Constant-multiplier SOS piece $\sigma_0^+$ for $q - 1$ on $[t, \infty)$. -/
  sigma0Pos : ℝ[X]
  /-- Ray-multiplier SOS piece $\sigma_1^+$ for $q - 1$ on $[t, \infty)$. -/
  sigma1Pos : ℝ[X]
  /-- Constant-multiplier SOS piece $\sigma_0^-$ for $q(-X) - 1$ on $[t, \infty)$. -/
  sigma0Neg : ℝ[X]
  /-- Ray-multiplier SOS piece $\sigma_1^-$ for $q(-X) - 1$ on $[t, \infty)$. -/
  sigma1Neg : ℝ[X]
  /-- Degree-bounded SOS witness for $\sigma_0^+$. -/
  hsigma0Pos : Optimization.SumOfSquares.IsUniBoundedSOS 2 sigma0Pos
  /-- Degree-bounded SOS witness for $\sigma_1^+$. -/
  hsigma1Pos : Optimization.SumOfSquares.IsUniBoundedSOS 1 sigma1Pos
  /-- Degree-bounded SOS witness for $\sigma_0^-$. -/
  hsigma0Neg : Optimization.SumOfSquares.IsUniBoundedSOS 2 sigma0Neg
  /-- Degree-bounded SOS witness for $\sigma_1^-$. -/
  hsigma1Neg : Optimization.SumOfSquares.IsUniBoundedSOS 1 sigma1Neg
  /-- Markov–Lukács ray identity for $q - 1$ on $[t, \infty)$. -/
  rayPos_eq :
    C lam0 + C lam1 * X + C lam2 * X ^ 2 + C lam4 * X ^ 4 - 1 = sigma0Pos + (X - C t) * sigma1Pos
  /-- Markov–Lukács ray identity for $q(-X) - 1$ on $[t, \infty)$. -/
  rayNeg_eq :
    (C lam0 + C lam1 * X + C lam2 * X ^ 2 + C lam4 * X ^ 4).comp (-X) - 1 =
      sigma0Neg + (X - C t) * sigma1Neg

namespace TwoSidedCert

/-- Certificate polynomial $q(x) = \lambda_0 + \lambda_1 x + \lambda_2 x^2 + \lambda_4 x^4$. -/
noncomputable def poly {t κ : ℝ} (c : TwoSidedCert t κ) : ℝ[X] :=
  C c.lam0 + C c.lam1 * X + C c.lam2 * X ^ 2 + C c.lam4 * X ^ 4
lemma poly_def {t κ : ℝ} (c : TwoSidedCert t κ) :
    c.poly = C c.lam0 + C c.lam1 * X + C c.lam2 * X ^ 2 + C c.lam4 * X ^ 4 := rfl

/-- Dual bound $B = \lambda_0 + \lambda_2 + \lambda_4 \kappa$ certified by `c`. -/
noncomputable def bound {t κ : ℝ} (c : TwoSidedCert t κ) : ℝ := c.lam0 + c.lam2 + c.lam4 * κ
lemma bound_def {t κ : ℝ} (c : TwoSidedCert t κ) : c.bound = c.lam0 + c.lam2 + c.lam4 * κ := rfl

/-- Certificate degree: $2$ when $\lambda_4 = 0$, and $4$ when $\lambda_4 > 0$. -/
noncomputable def degree {t κ : ℝ} (c : TwoSidedCert t κ) : ℕ := if c.lam4 = 0 then 2 else 4
lemma degree_def {t κ : ℝ} (c : TwoSidedCert t κ) : c.degree = if c.lam4 = 0 then 2 else 4 := rfl

/-- Pointwise nonnegativity $0 \le q(x)$ on $\mathbb{R}$. -/
theorem eval_nonneg {t κ : ℝ} (c : TwoSidedCert t κ) (x : ℝ) : 0 ≤ c.poly.eval x := by
  rw [poly_def, c.poly_eq_sq_add_sq]; simp only [eval_add, eval_pow]; positivity

/-- Pointwise indicator domination $1 \le q(x)$ on $[t, \infty)$. -/
theorem one_le_eval_of_ge {t κ : ℝ} (c : TwoSidedCert t κ) {x : ℝ} (hx : t ≤ x) :
    1 ≤ c.poly.eval x := by
  have hev := congrArg (Polynomial.eval x) c.rayPos_eq; rw [← poly_def] at hev
  simp only [eval_sub, eval_one, eval_add, eval_mul, eval_X, eval_C] at hev
  linarith [c.hsigma0Pos.eval_nonneg x, mul_nonneg (sub_nonneg.mpr hx) (c.hsigma1Pos.eval_nonneg x)]

/-- Pointwise indicator domination $1 \le q(x)$ on $(-\infty, -t]$. -/
theorem one_le_eval_of_le_neg {t κ : ℝ} (c : TwoSidedCert t κ) {x : ℝ} (hx : x ≤ -t) :
    1 ≤ c.poly.eval x := by
  have hev := congrArg (Polynomial.eval (-x)) c.rayNeg_eq; rw [← poly_def] at hev
  simp only [eval_sub, eval_one, eval_comp, eval_neg, eval_X, neg_neg, eval_add, eval_mul,
    eval_C] at hev
  linarith [c.hsigma0Neg.eval_nonneg (-x),
    mul_nonneg (by linarith : 0 ≤ -x - t) (c.hsigma1Neg.eval_nonneg (-x))]

/-- Pointwise indicator domination $1 \le q(x)$ on $\{x : \mathbb{R} \mid t \le |x|\}$. -/
theorem one_le_eval_of_abs_ge {t κ : ℝ} (c : TwoSidedCert t κ) {x : ℝ} (hx : t ≤ |x|) :
    1 ≤ c.poly.eval x := by
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx; exact c.one_le_eval_of_ge hx
  · rw [abs_of_nonpos hx0] at hx; exact c.one_le_eval_of_le_neg (by linarith)

end TwoSidedCert

private lemma integral_poly_le_bound {κ : ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ boundedKurtosisClass κ) {lam0 lam1 lam2 lam4 : ℝ} (hlam4 : 0 ≤ lam4)
    {p : ℝ[X]} (hp : p = C lam0 + C lam1 * X + C lam2 * X ^ 2 + C lam4 * X ^ 4)
    {S : Set ℝ} (hSm : MeasurableSet S) (hpt : ∀ x, S.indicator (fun _ ↦ (1 : ℝ)) x ≤ p.eval x) :
    (μ : Measure ℝ).real S ≤ lam0 + lam2 + lam4 * κ := by
  rw [mem_boundedKurtosisClass_iff] at hμ; rcases hμ with ⟨hLp, h1, h2, h4⟩
  have hi0 : Integrable (fun _ : ℝ ↦ lam0) (μ : Measure ℝ) := integrable_const lam0
  have hi1 : Integrable (fun x : ℝ ↦ lam1 * x) (μ : Measure ℝ) :=
    (integrable_of_memLp_four hLp).const_mul lam1
  have hi2 : Integrable (fun x : ℝ ↦ lam2 * x ^ 2) (μ : Measure ℝ) :=
    (integrable_sq_of_memLp_four hLp).const_mul lam2
  have hi4 : Integrable (fun x : ℝ ↦ lam4 * x ^ 4) (μ : Measure ℝ) :=
    (integrable_pow_four_of_memLp_four hLp).const_mul lam4
  have hp_eval : (fun x : ℝ ↦ p.eval x) =
      fun x ↦ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4 := by
    ext x; rw [hp]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have hp_int : Integrable (fun x : ℝ ↦ p.eval x) (μ : Measure ℝ) := by
    rw [hp_eval]; exact ((hi0.add hi1).add hi2).add hi4
  have hmono := integral_mono ((integrable_const (1 : ℝ)).indicator hSm) hp_int hpt
  rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one, hp_eval,
    integral_add (f := fun x ↦ lam0 + lam1 * x + lam2 * x ^ 2) (g := fun x ↦ lam4 * x ^ 4)
      ((hi0.add hi1).add hi2) hi4,
    integral_add (f := fun x ↦ lam0 + lam1 * x) (g := fun x ↦ lam2 * x ^ 2) (hi0.add hi1) hi2,
    integral_add (f := fun _ ↦ lam0) (g := fun x ↦ lam1 * x) hi0 hi1,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, h1, h2] at hmono
  linarith [mul_le_mul_of_nonneg_left h4 hlam4]

/-- **Weak duality (one-sided)**: every `OneSidedCert t κ` certifies
`(μ : Measure ℝ).real (Set.Ici t) ≤ c.bound` for all `μ ∈ boundedKurtosisClass κ`. -/
theorem lem_weak_duality_oneSided {t κ : ℝ} (c : OneSidedCert t κ) {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ boundedKurtosisClass κ) : (μ : Measure ℝ).real (Set.Ici t) ≤ c.bound := by
  rw [OneSidedCert.bound_def]
  refine integral_poly_le_bound hμ c.lam4_nonneg c.poly_def measurableSet_Ici fun x ↦ ?_
  by_cases hx : x ∈ Set.Ici t
  · rw [Set.indicator_of_mem hx]; exact c.one_le_eval_of_ge hx
  · rw [Set.indicator_of_notMem hx]; exact c.eval_nonneg x

/-- Supremum form of one-sided weak duality: for `1 ≤ κ`, `tailSupOne t κ ≤ c.bound`. -/
theorem tailSupOne_le_of_cert {t κ : ℝ} (hκ : 1 ≤ κ) (c : OneSidedCert t κ) :
    tailSupOne t κ ≤ c.bound := tailSupOne_le_of_forall hκ fun _ hμ ↦ lem_weak_duality_oneSided c hμ

/-- **Weak duality (two-sided)**: every `TwoSidedCert t κ` certifies
`(μ : Measure ℝ).real {x : ℝ | t ≤ |x|} ≤ c.bound` for all `μ ∈ boundedKurtosisClass κ`. -/
theorem lem_weak_duality_twoSided {t κ : ℝ} (c : TwoSidedCert t κ) {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ boundedKurtosisClass κ) : (μ : Measure ℝ).real {x : ℝ | t ≤ |x|} ≤ c.bound := by
  rw [TwoSidedCert.bound_def]
  refine integral_poly_le_bound hμ c.lam4_nonneg c.poly_def
      (measurableSet_le measurable_const continuous_abs.measurable) fun x ↦ ?_
  by_cases hx : x ∈ {y : ℝ | t ≤ |y|}
  · rw [Set.indicator_of_mem hx]; exact c.one_le_eval_of_abs_ge hx
  · rw [Set.indicator_of_notMem hx]; exact c.eval_nonneg x

/-- Supremum form of two-sided weak duality: for `1 ≤ κ`, `tailSupTwo t κ ≤ c.bound`. -/
theorem tailSupTwo_le_of_cert {t κ : ℝ} (hκ : 1 ≤ κ) (c : TwoSidedCert t κ) :
    tailSupTwo t κ ≤ c.bound := tailSupTwo_le_of_forall hκ fun _ hμ ↦ lem_weak_duality_twoSided c hμ

/-- Existence of a degree-`d` one-sided SOS certificate attaining `tailSupOne t κ` exactly. -/
def HasExactCertOfDegree (t κ : ℝ) (d : ℕ) : Prop :=
  ∃ c : OneSidedCert t κ, c.bound = tailSupOne t κ ∧ c.degree = d
lemma hasExactCertOfDegree_def (t κ : ℝ) (d : ℕ) : HasExactCertOfDegree t κ d =
    ∃ c : OneSidedCert t κ, c.bound = tailSupOne t κ ∧ c.degree = d := rfl
theorem hasExactCertOfDegree_iff {t κ : ℝ} {d : ℕ} : HasExactCertOfDegree t κ d ↔
    ∃ c : OneSidedCert t κ, c.bound = tailSupOne t κ ∧ c.degree = d := Iff.rfl

/-- The proof degree $\mathrm{PD}(t, \kappa)$: the least degree (`2` or `4`) of an exact
one-sided certificate attaining `tailSupOne t κ`, defaulting to `0` when neither exists. -/
noncomputable def proofDegree (t κ : ℝ) : ℕ :=
  @ite ℕ (HasExactCertOfDegree t κ 2) (Classical.propDecidable _) 2
    (@ite ℕ (HasExactCertOfDegree t κ 4) (Classical.propDecidable _) 4 0)
lemma proofDegree_def (t κ : ℝ) : proofDegree t κ =
    @ite ℕ (HasExactCertOfDegree t κ 2) (Classical.propDecidable _) 2
      (@ite ℕ (HasExactCertOfDegree t κ 4) (Classical.propDecidable _) 4 0) := rfl
theorem proofDegree_eq_two_iff {t κ : ℝ} : proofDegree t κ = 2 ↔ HasExactCertOfDegree t κ 2 := by
  classical
  rw [proofDegree_def]; split_ifs <;> simp_all
theorem proofDegree_eq_four_iff {t κ : ℝ} :
    proofDegree t κ = 4 ↔ ¬ HasExactCertOfDegree t κ 2 ∧ HasExactCertOfDegree t κ 4 := by
  classical
  rw [proofDegree_def]; split_ifs <;> simp_all
theorem proofDegree_eq_zero_iff {t κ : ℝ} :
    proofDegree t κ = 0 ↔ ¬ HasExactCertOfDegree t κ 2 ∧ ¬ HasExactCertOfDegree t κ 4 := by
  classical
  rw [proofDegree_def]; split_ifs <;> simp_all

end Certificates

end Papers.arxiv_2607_05226
