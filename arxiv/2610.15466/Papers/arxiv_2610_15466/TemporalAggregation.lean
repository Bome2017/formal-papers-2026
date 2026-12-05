module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Henrique M. Oliveira,
   "Temporal invariance of evolutionary entropy and comparative demographic analysis",
   arXiv:2610.15466 (v1), https://arxiv.org/abs/2610.15466. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15466.Defs
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Temporal Aggregation and Exact Continuous Reconstruction

Temporal age-class partitions, translated-grid correspondences, conditional within-class
reproductive densities, and exact continuous reconstruction of cycle entropy, generation time,
evolutionary entropy, and reproductive potential for `arXiv:2610.15466v1` under standard Lean
axioms.

## Main declarations

- Partition & volume: `measurableSet_translatedAgeClass`, `measurableSet_ageClass`,
  `pairwiseDisjoint_translatedAgeClass`, `pairwiseDisjoint_ageClass`,
  `iUnion_translatedAgeClass`, `iUnion_ageClass`, `volume_translatedAgeClass`, `volume_ageClass`.
- Translated-grid shift correspondence: `translatedClassProb_eq_classProb_shift`,
  `translatedCondClassDensity_eq_shift`, `translatedWithinClassEntropy_eq_shift`,
  `translatedCondMeanAge_eq_shift`, `translatedWithinClassDisplacement_eq_shift`.
- Class probabilities & conditional densities: `translatedClassProb_nonneg`, `classProb_nonneg`,
  `hasSum_classProb`, `tsum_classProb_eq_integral`, `tsum_classProb_eq_one`,
  `hasSum_translatedClassProb`, `tsum_translatedClassProb_eq_integral`,
  `tsum_translatedClassProb_eq_one`, `integral_condClassDensity_eq_one`,
  `integral_translatedCondClassDensity_eq_one`, `mul_condClassDensity_eq`,
  `mul_translatedCondClassDensity_eq`, `mul_condClassDensity_ae_eq`,
  `mul_translatedCondClassDensity_ae_eq`, `ae_eq_of_classProb_and_condClassDensity_eq`.
- Exact entropy reconstruction: `neg_setIntegral_mul_log_eq`,
  `summable_classProb_mul_withinClassEntropy`, `general_exact_entropy_reconstruction`,
  `reconstructedCycleEntropy_eq`, `summable_translatedClassProb_mul_withinClassEntropy`,
  `translated_exact_entropy_reconstruction`.
- Exact generation-time reconstruction: `condMeanAge_eq_integral_condClassDensity`,
  `translatedCondMeanAge_eq_integral_condClassDensity`, `classProb_mul_condMeanAge_eq`,
  `translatedClassProb_mul_condMeanAge_eq`, `summable_classProb_mul_condMeanAge`,
  `generation_time_exact_invariance`, `reconstructedGenerationTime_eq`,
  `summable_translatedClassProb_mul_condMeanAge`, `translated_generation_time_exact_invariance`.
- Displacements, class units & reproductive potential: `translatedCondMeanAge_eq_add_displacement`,
  `condMeanAge_eq_add_withinClassDisplacement`,
  `summable_classProb_mul_add_withinClassDisplacement`,
  `generationTime_eq_tsum_add_withinClassDisplacement`,
  `evolutionaryEntropy_eq_div_tsum_add_withinClassDisplacement`,
  `summable_classUnitGenerationTime`, `mul_classUnitGenerationTime_eq`, `generationTime_pos`,
  `classUnitGenerationTime_pos`, `reconstructedEvolutionaryEntropy_eq`,
  `reconstructedPotential_eq_sub_evolutionaryEntropy`, `potential_exact_reconstruction`.

## Source correspondence

In `temporal_invariance_theory_REV_SUBMISSION_CLEAN.tex`
(`arXiv:2610.15466v1`):
- `\label{subsec:continuous_to_discrete}`, `\label{rem:translated_temporal_grids}`:
  interval partition, Lebesgue measure, and translated-to-origin shift theorems.
- `\label{eq:general_conditional_class_density}`, `\label{eq:general_class_factorization}`:
  `integral_condClassDensity_eq_one`, `mul_condClassDensity_eq`, `mul_condClassDensity_ae_eq`,
  `ae_eq_of_classProb_and_condClassDensity_eq`.
- `\label{thm:general_exact_entropy_reconstruction}`,
  `\label{eq:general_exact_entropy_partition}`:
  `neg_setIntegral_mul_log_eq`, `summable_classProb_mul_withinClassEntropy`,
  `general_exact_entropy_reconstruction`, `reconstructedCycleEntropy_eq`,
  `translated_exact_entropy_reconstruction`.
- `\label{eq:class_mean_age}`,
  `\label{eq:generation_time_exact_invariance}`:
  `condMeanAge_eq_integral_condClassDensity`, `classProb_mul_condMeanAge_eq`,
  `generation_time_exact_invariance`, `reconstructedGenerationTime_eq`,
  `translated_generation_time_exact_invariance`.
- `\label{eq:general_exact_generation_partition}`, `\label{eq:evolutionary_entropy_class_units}`:
  `condMeanAge_eq_add_withinClassDisplacement`,
  `generationTime_eq_tsum_add_withinClassDisplacement`,
  `evolutionaryEntropy_eq_div_tsum_add_withinClassDisplacement`,
  `mul_classUnitGenerationTime_eq`, `reconstructedEvolutionaryEntropy_eq`.
- `\label{cor:potential_exact_reconstruction}`,
  `\label{app:potential_proofs}`:
  `reconstructedPotential_eq_sub_evolutionaryEntropy`, `potential_exact_reconstruction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_15466

open MeasureTheory Set

/-! ### Interval partition properties and translated grids -/

/-- Every translated temporal age class `[a₀ + j * h, a₀ + (j + 1) * h)` is Borel measurable. -/
theorem measurableSet_translatedAgeClass (a₀ h : ℝ) (j : ℕ) :
    MeasurableSet (translatedAgeClass a₀ h j) := by
  rw [translatedAgeClass_def]
  exact measurableSet_Ico

/-- Every temporal age class `[j * h, (j + 1) * h)` anchored at `0` is Borel measurable. -/
theorem measurableSet_ageClass (h : ℝ) (j : ℕ) :
    MeasurableSet (ageClass h j) := by
  rw [← translatedAgeClass_zero]
  exact measurableSet_translatedAgeClass 0 h j

private lemma translatedAgeClass_subset_Ici (a₀ h : ℝ) (j : ℕ) :
    translatedAgeClass a₀ h j ⊆ Ici a₀ := by
  intro a ha
  rw [mem_translatedAgeClass_iff] at ha
  have hh : 0 < h := by linarith
  have hj : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh.le
  exact mem_Ici.mpr (by linarith)

private lemma ageClass_subset_Ici (h : ℝ) (j : ℕ) :
    ageClass h j ⊆ Ici (0 : ℝ) := by
  rw [← translatedAgeClass_zero]
  exact translatedAgeClass_subset_Ici 0 h j

/-- The translated age classes `[a₀ + j * h, a₀ + (j + 1) * h)` are pairwise disjoint. -/
theorem pairwiseDisjoint_translatedAgeClass (a₀ h : ℝ) :
    Pairwise (Function.onFun Disjoint (translatedAgeClass a₀ h)) := by
  have hmono : ∀ {i j : ℕ}, i < j → Disjoint (translatedAgeClass a₀ h i)
      (translatedAgeClass a₀ h j) := by
    intro i j hij
    rw [disjoint_left]
    intro a hai haj
    rw [mem_translatedAgeClass_iff] at hai haj
    have hh : 0 < h := by linarith
    have hij' : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hstep : a₀ + ((i : ℝ) + 1) * h ≤ a₀ + (j : ℝ) * h := by
      linarith [mul_le_mul_of_nonneg_right hij' hh.le]
    linarith
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hmono hlt
  · exact (hij rfl).elim
  · exact (hmono hgt).symm

/-- The temporal age classes `[j * h, (j + 1) * h)` anchored at `0` are pairwise disjoint. -/
theorem pairwiseDisjoint_ageClass (h : ℝ) :
    Pairwise (Function.onFun Disjoint (ageClass h)) := by
  rw [← funext (translatedAgeClass_zero h)]
  exact pairwiseDisjoint_translatedAgeClass 0 h

/-- For positive mesh width `h`, the translated age classes partition `[a₀, ∞)`. -/
theorem iUnion_translatedAgeClass (a₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    ⋃ j : ℕ, translatedAgeClass a₀ h j = Ici a₀ := by
  ext a
  simp only [mem_iUnion, mem_translatedAgeClass_iff, mem_Ici]
  constructor
  · rintro ⟨j, hj₁, _⟩
    have hj0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh.le
    linarith
  · intro ha
    refine ⟨⌊(a - a₀) / h⌋₊, ?_, ?_⟩
    · have hnonneg : 0 ≤ (a - a₀) / h := div_nonneg (sub_nonneg.mpr ha) hh.le
      have hfl : (⌊(a - a₀) / h⌋₊ : ℝ) * h ≤ a - a₀ :=
        (le_div_iff₀ hh).mp (Nat.floor_le hnonneg)
      linarith
    · have hlt : a - a₀ < ((⌊(a - a₀) / h⌋₊ : ℝ) + 1) * h :=
        (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((a - a₀) / h))
      linarith

/-- For positive mesh width `h`, the temporal age classes partition `[0, ∞)`. -/
theorem iUnion_ageClass {h : ℝ} (hh : 0 < h) :
    ⋃ j : ℕ, ageClass h j = Ici (0 : ℝ) := by
  simpa only [translatedAgeClass_zero] using iUnion_translatedAgeClass 0 hh

/-- Every translated temporal age class of nonnegative width `h` has Lebesgue measure `h`. -/
theorem volume_translatedAgeClass (a₀ : ℝ) {h : ℝ} (hh : 0 ≤ h) (j : ℕ) :
    volume.real (translatedAgeClass a₀ h j) = h := by
  rw [translatedAgeClass_def, Real.volume_real_Ico_of_le (by linarith)]
  ring

/-- Every temporal age class of nonnegative width `h` has Lebesgue measure `h`. -/
theorem volume_ageClass {h : ℝ} (hh : 0 ≤ h) (j : ℕ) :
    volume.real (ageClass h j) = h := by
  simpa only [translatedAgeClass_zero] using volume_translatedAgeClass 0 hh j

/-! ### Shift correspondence between translated and origin-anchored grids -/

private lemma preimage_add_left_translatedAgeClass (a₀ h : ℝ) (j : ℕ) :
    (a₀ + ·) ⁻¹' translatedAgeClass a₀ h j = ageClass h j := by
  ext u
  simp only [mem_preimage, mem_translatedAgeClass_iff, mem_ageClass_iff]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private lemma preimage_add_left_Ici (a₀ : ℝ) :
    (a₀ + ·) ⁻¹' Ici a₀ = Ici (0 : ℝ) := by
  ext u
  simp only [mem_preimage, mem_Ici]
  constructor <;> intro hu <;> linarith

private lemma setIntegral_translatedAgeClass (a₀ h : ℝ) (j : ℕ) (g : ℝ → ℝ) :
    ∫ a in translatedAgeClass a₀ h j, g a = ∫ u in ageClass h j, g (a₀ + u) := by
  rw [← preimage_add_left_translatedAgeClass a₀ h j]
  exact ((measurePreserving_add_left volume a₀).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft a₀).measurableEmbedding g (translatedAgeClass a₀ h j)).symm

private lemma setIntegral_Ici_shift (a₀ : ℝ) (g : ℝ → ℝ) :
    ∫ a in Ici a₀, g a = ∫ u in Ici (0 : ℝ), g (a₀ + u) := by
  rw [← preimage_add_left_Ici a₀]
  exact ((measurePreserving_add_left volume a₀).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft a₀).measurableEmbedding g (Ici a₀)).symm

private lemma integrableOn_ageClass_shift_iff (a₀ h : ℝ) (j : ℕ) (g : ℝ → ℝ) :
    IntegrableOn (fun u ↦ g (a₀ + u)) (ageClass h j) volume ↔
      IntegrableOn g (translatedAgeClass a₀ h j) volume := by
  rw [← preimage_add_left_translatedAgeClass a₀ h j]
  exact (measurePreserving_add_left volume a₀).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft a₀).measurableEmbedding

private lemma integrableOn_Ici_shift_iff (a₀ : ℝ) (g : ℝ → ℝ) :
    IntegrableOn (fun u ↦ g (a₀ + u)) (Ici (0 : ℝ)) volume ↔
      IntegrableOn g (Ici a₀) volume := by
  rw [← preimage_add_left_Ici a₀]
  exact (measurePreserving_add_left volume a₀).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft a₀).measurableEmbedding

/-- Class probabilities on the translated grid anchored at `a₀` coincide with origin-anchored
class probabilities of the shifted density `u ↦ p (a₀ + u)`. -/
theorem translatedClassProb_eq_classProb_shift (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedClassProb a₀ p h j = classProb (fun u ↦ p (a₀ + u)) h j := by
  rw [translatedClassProb_def, classProb_def, setIntegral_translatedAgeClass]

/-- Conditional within-class densities on the translated grid anchored at `a₀` coincide at
`a₀ + u` with the origin-anchored conditional densities of `s ↦ p (a₀ + s)` at `u`. -/
theorem translatedCondClassDensity_eq_shift (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) (u : ℝ) :
    translatedCondClassDensity a₀ p h j (a₀ + u) =
      condClassDensity (fun s ↦ p (a₀ + s)) h j u := by
  simp only [translatedCondClassDensity_apply, condClassDensity_apply,
    translatedClassProb_eq_classProb_shift]

/-- Within-class cycle entropies on the translated grid anchored at `a₀` coincide with
origin-anchored within-class cycle entropies of the shifted density `u ↦ p (a₀ + u)`. -/
theorem translatedWithinClassEntropy_eq_shift (a₀ τ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedWithinClassEntropy a₀ τ p h j =
      withinClassEntropy τ (fun u ↦ p (a₀ + u)) h j := by
  rw [translatedWithinClassEntropy_def, withinClassEntropy_def, setIntegral_translatedAgeClass]
  simp only [translatedCondClassDensity_eq_shift]

/-- On any non-empty translated age class where `p` and `a ↦ a * p a` are integrable, the
conditional mean age shifts additively by the origin `a₀`. -/
theorem translatedCondMeanAge_eq_shift {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ} {j : ℕ}
    (hP : 0 < translatedClassProb a₀ p h j)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (translatedAgeClass a₀ h j) volume)
    (hp_int : IntegrableOn p (translatedAgeClass a₀ h j) volume) :
    translatedCondMeanAge a₀ p h j = a₀ + condMeanAge (fun u ↦ p (a₀ + u)) h j := by
  have hP_shift : classProb (fun u ↦ p (a₀ + u)) h j ≠ 0 := by
    rw [← translatedClassProb_eq_classProb_shift]
    exact hP.ne'
  have hp_sh : IntegrableOn (fun u ↦ p (a₀ + u)) (ageClass h j) volume :=
    (integrableOn_ageClass_shift_iff a₀ h j p).mpr hp_int
  have hap_sh : IntegrableOn (fun u ↦ (a₀ + u) * p (a₀ + u)) (ageClass h j) volume :=
    (integrableOn_ageClass_shift_iff a₀ h j (fun a ↦ a * p a)).mpr hap_int
  have hup_sh : IntegrableOn (fun u ↦ u * p (a₀ + u)) (ageClass h j) volume := by
    refine IntegrableOn.congr_fun (hap_sh.sub (hp_sh.const_mul a₀)) (fun u _ ↦ ?_)
      (measurableSet_ageClass h j)
    simp only [Pi.sub_apply]
    ring
  rw [translatedCondMeanAge_def, condMeanAge_def, translatedClassProb_eq_classProb_shift,
    setIntegral_translatedAgeClass]
  have hsplit : (∫ u in ageClass h j, (a₀ + u) * p (a₀ + u)) =
      a₀ * classProb (fun u ↦ p (a₀ + u)) h j + ∫ u in ageClass h j, u * p (a₀ + u) := by
    have hfun : (fun u ↦ (a₀ + u) * p (a₀ + u)) =
        fun u ↦ a₀ * p (a₀ + u) + u * p (a₀ + u) := by
      ext u; ring
    rw [hfun, integral_add (hp_sh.const_mul a₀) hup_sh, integral_const_mul, classProb_def]
  rw [hsplit, add_div, mul_div_cancel_right₀ a₀ hP_shift]

/-- Mean within-class displacement on the translated grid relative to `j ↦ a₀ + uRep j`
coincides with the origin-anchored displacement of `u ↦ p (a₀ + u)` relative to `uRep`. -/
theorem translatedWithinClassDisplacement_eq_shift
    (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (uRep : ℕ → ℝ) (j : ℕ) :
    translatedWithinClassDisplacement a₀ p h (fun k ↦ a₀ + uRep k) j =
      withinClassDisplacement (fun u ↦ p (a₀ + u)) h uRep j := by
  rw [translatedWithinClassDisplacement_def, withinClassDisplacement_def,
    setIntegral_translatedAgeClass]
  congr 1
  ext u
  rw [translatedCondClassDensity_eq_shift]
  ring

/-! ### Class probabilities and conditional within-class densities -/

/-- Class probabilities on a translated grid are nonnegative whenever `p` is nonnegative on
`[a₀, ∞)`. -/
theorem translatedClassProb_nonneg {a₀ : ℝ} {p : ℝ → ℝ} (hp : ∀ a ∈ Ici a₀, 0 ≤ p a)
    (h : ℝ) (j : ℕ) :
    0 ≤ translatedClassProb a₀ p h j := by
  rw [translatedClassProb_def]
  exact setIntegral_nonneg (measurableSet_translatedAgeClass a₀ h j) fun a ha ↦
    hp a (translatedAgeClass_subset_Ici a₀ h j ha)

/-- Class probabilities are nonnegative whenever `p` is nonnegative on `[0, ∞)`. -/
theorem classProb_nonneg {p : ℝ → ℝ} (hp : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (h : ℝ) (j : ℕ) :
    0 ≤ classProb p h j := by
  rw [← translatedClassProb_zero]
  exact translatedClassProb_nonneg hp h j

private lemma setIntegral_Ici_zero_eq_Ici_of_ae_zero {a₀ : ℝ} {f : ℝ → ℝ}
    (ha₀ : 0 ≤ a₀) (hf_int : IntegrableOn f (Ici 0) volume)
    (hf_zero : ∀ᵐ a ∂volume.restrict (Ico 0 a₀), f a = 0) :
    ∫ a in Ici (0 : ℝ), f a = ∫ a in Ici a₀, f a := by
  have hunion : Ico (0 : ℝ) a₀ ∪ Ici a₀ = Ici (0 : ℝ) := Ico_union_Ici_eq_Ici ha₀
  have hdisj : Disjoint (Ico (0 : ℝ) a₀) (Ici a₀) := by
    rw [disjoint_left]
    intro a ha₁ ha₂
    exact not_lt_of_ge (mem_Ici.mp ha₂) ha₁.2
  rw [← hunion, setIntegral_union hdisj measurableSet_Ici
    (hf_int.mono_set (by rw [← hunion]; exact subset_union_left))
    (hf_int.mono_set (by rw [← hunion]; exact subset_union_right)),
    integral_eq_zero_of_ae hf_zero, zero_add]

/-- For `h > 0` and `p` integrable on `[0, ∞)`, the age-class probabilities sum to
`∫ a in Ici 0, p a`. -/
theorem hasSum_classProb {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp_int : IntegrableOn p (Ici 0) volume) :
    HasSum (classProb p h) (∫ a in Ici (0 : ℝ), p a) := by
  have hiU := iUnion_ageClass hh
  rw [← hiU] at hp_int ⊢
  exact (hasSum_integral_iUnion (measurableSet_ageClass h) (pairwiseDisjoint_ageClass h)
    hp_int).congr_fun fun j ↦ classProb_def p h j

/-- For `h > 0` and `p` integrable on `[0, ∞)`, `∑' j, classProb p h j = ∫ a in Ici 0, p a`. -/
theorem tsum_classProb_eq_integral {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp_int : IntegrableOn p (Ici 0) volume) :
    ∑' j : ℕ, classProb p h j = ∫ a in Ici (0 : ℝ), p a :=
  (hasSum_classProb hh hp_int).tsum_eq

/-- If `p` integrates to `1` on `[0, ∞)` and `h > 0`, the age-class probabilities sum to `1`. -/
theorem tsum_classProb_eq_one {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp_one : ∫ a in Ici (0 : ℝ), p a = 1) :
    ∑' j : ℕ, classProb p h j = 1 := by
  have hp_int : IntegrableOn p (Ici 0) volume := by
    by_contra hnot
    rw [integral_undef hnot] at hp_one
    exact zero_ne_one hp_one
  rw [tsum_classProb_eq_integral hh hp_int, hp_one]

/-- For `h > 0`, `0 ≤ a₀`, and `p` integrable on `[0, ∞)` vanishing almost everywhere on
`[0, a₀)`, the translated class probabilities sum to `∫ a in Ici 0, p a`. -/
theorem hasSum_translatedClassProb {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (ha₀ : 0 ≤ a₀)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hp_zero : ∀ᵐ a ∂volume.restrict (Ico 0 a₀), p a = 0) :
    HasSum (translatedClassProb a₀ p h) (∫ a in Ici (0 : ℝ), p a) := by
  rw [setIntegral_Ici_zero_eq_Ici_of_ae_zero ha₀ hp_int hp_zero]
  have hp_a₀ : IntegrableOn p (Ici a₀) volume :=
    hp_int.mono_set (Ici_subset_Ici.mpr ha₀)
  have hiU := iUnion_translatedAgeClass a₀ hh
  rw [← hiU] at hp_a₀ ⊢
  exact (hasSum_integral_iUnion (measurableSet_translatedAgeClass a₀ h)
    (pairwiseDisjoint_translatedAgeClass a₀ h) hp_a₀).congr_fun fun j ↦
      translatedClassProb_def a₀ p h j

/-- For `h > 0`, `0 ≤ a₀`, and `p` integrable on `[0, ∞)` vanishing almost everywhere on
`[0, a₀)`, `∑' j, translatedClassProb a₀ p h j = ∫ a in Ici 0, p a`. -/
theorem tsum_translatedClassProb_eq_integral {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (ha₀ : 0 ≤ a₀) (hp_int : IntegrableOn p (Ici 0) volume)
    (hp_zero : ∀ᵐ a ∂volume.restrict (Ico 0 a₀), p a = 0) :
    ∑' j : ℕ, translatedClassProb a₀ p h j = ∫ a in Ici (0 : ℝ), p a :=
  (hasSum_translatedClassProb hh ha₀ hp_int hp_zero).tsum_eq

/-- If `p` integrates to `1` on `[0, ∞)`, vanishes almost everywhere on `[0, a₀)` (`0 ≤ a₀`),
and `h > 0`, the translated class probabilities sum to `1`. -/
theorem tsum_translatedClassProb_eq_one {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (ha₀ : 0 ≤ a₀) (hp_one : ∫ a in Ici (0 : ℝ), p a = 1)
    (hp_zero : ∀ᵐ a ∂volume.restrict (Ico 0 a₀), p a = 0) :
    ∑' j : ℕ, translatedClassProb a₀ p h j = 1 := by
  have hp_int : IntegrableOn p (Ici 0) volume := by
    by_contra hnot
    rw [integral_undef hnot] at hp_one
    exact zero_ne_one hp_one
  rw [tsum_translatedClassProb_eq_integral hh ha₀ hp_int hp_zero, hp_one]

/-- Every conditional within-class density on a non-null age class integrates to `1` over that
class. -/
theorem integral_condClassDensity_eq_one {p : ℝ → ℝ} {h : ℝ} {j : ℕ}
    (hP : classProb p h j ≠ 0) :
    ∫ a in ageClass h j, condClassDensity p h j a = 1 := by
  simp only [condClassDensity_apply, integral_div, ← classProb_def, div_self hP]

/-- Every translated conditional within-class density on a non-null translated class integrates
to `1` over that class. -/
theorem integral_translatedCondClassDensity_eq_one {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ} {j : ℕ}
    (hP : translatedClassProb a₀ p h j ≠ 0) :
    ∫ a in translatedAgeClass a₀ h j, translatedCondClassDensity a₀ p h j a = 1 := by
  simp only [translatedCondClassDensity_apply, integral_div, ← translatedClassProb_def,
    div_self hP]

/-- Whenever `classProb p h j ≠ 0`, `p` factors pointwise as
`classProb p h j * condClassDensity p h j a`. -/
theorem mul_condClassDensity_eq {p : ℝ → ℝ} {h : ℝ} {j : ℕ}
    (hP : classProb p h j ≠ 0) (a : ℝ) :
    classProb p h j * condClassDensity p h j a = p a := by
  rw [condClassDensity_apply, mul_div_cancel₀ (p a) hP]

/-- Whenever `translatedClassProb a₀ p h j ≠ 0`, `p` factors pointwise as
`translatedClassProb a₀ p h j * translatedCondClassDensity a₀ p h j a`. -/
theorem mul_translatedCondClassDensity_eq {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ} {j : ℕ}
    (hP : translatedClassProb a₀ p h j ≠ 0) (a : ℝ) :
    translatedClassProb a₀ p h j * translatedCondClassDensity a₀ p h j a = p a := by
  rw [translatedCondClassDensity_apply, mul_div_cancel₀ (p a) hP]

private lemma ae_zero_on_translatedAgeClass_of_prob_eq_zero {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    {j : ℕ} (hp_nonneg : ∀ a ∈ translatedAgeClass a₀ h j, 0 ≤ p a)
    (hp_int : IntegrableOn p (translatedAgeClass a₀ h j) volume)
    (hP : translatedClassProb a₀ p h j = 0) :
    p =ᵐ[volume.restrict (translatedAgeClass a₀ h j)] 0 := by
  rw [translatedClassProb_def] at hP
  exact (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem (measurableSet_translatedAgeClass a₀ h j) hp_nonneg) hp_int).mp hP

/-- For a nonnegative integrable density on `translatedAgeClass a₀ h j`, the factorization
`translatedClassProb a₀ p h j * translatedCondClassDensity a₀ p h j a = p a` holds almost
everywhere on `translatedAgeClass a₀ h j` even when the class probability vanishes. -/
theorem mul_translatedCondClassDensity_ae_eq {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ} {j : ℕ}
    (hp_nonneg : ∀ a ∈ translatedAgeClass a₀ h j, 0 ≤ p a)
    (hp_int : IntegrableOn p (translatedAgeClass a₀ h j) volume) :
    (fun a ↦ translatedClassProb a₀ p h j * translatedCondClassDensity a₀ p h j a)
      =ᵐ[volume.restrict (translatedAgeClass a₀ h j)] p := by
  by_cases hP : translatedClassProb a₀ p h j = 0
  · have hp0 := ae_zero_on_translatedAgeClass_of_prob_eq_zero hp_nonneg hp_int hP
    filter_upwards [hp0] with a ha
    simp [hP, ha]
  · exact Filter.Eventually.of_forall (mul_translatedCondClassDensity_eq hP)

/-- For a nonnegative integrable density on `ageClass h j`, the factorization
`classProb p h j * condClassDensity p h j a = p a` holds almost everywhere on `ageClass h j`
even when the class probability vanishes. -/
theorem mul_condClassDensity_ae_eq {p : ℝ → ℝ} {h : ℝ} {j : ℕ}
    (hp_nonneg : ∀ a ∈ ageClass h j, 0 ≤ p a)
    (hp_int : IntegrableOn p (ageClass h j) volume) :
    (fun a ↦ classProb p h j * condClassDensity p h j a)
      =ᵐ[volume.restrict (ageClass h j)] p := by
  simpa only [translatedAgeClass_zero, translatedClassProb_zero, translatedCondClassDensity_zero]
    using mul_translatedCondClassDensity_ae_eq (a₀ := 0)
      (by simpa only [translatedAgeClass_zero] using hp_nonneg)
      (by simpa only [translatedAgeClass_zero] using hp_int)

/-- Two nonnegative integrable densities on `[0, ∞)` with identical class probabilities and
almost-everywhere identical conditional densities on every non-empty class agree almost
everywhere on `[0, ∞)`. -/
theorem ae_eq_of_classProb_and_condClassDensity_eq {p q : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hq_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ q a)
    (hp_int : IntegrableOn p (Ici 0) volume) (hq_int : IntegrableOn q (Ici 0) volume)
    (hprob : ∀ j, classProb p h j = classProb q h j)
    (hcond : ∀ j, classProb p h j ≠ 0 →
      condClassDensity p h j =ᵐ[volume.restrict (ageClass h j)] condClassDensity q h j) :
    p =ᵐ[volume.restrict (Ici (0 : ℝ))] q := by
  rw [← iUnion_ageClass hh]
  refine (MeasureTheory.ae_restrict_iUnion_iff (ageClass h) (fun a ↦ p a = q a)).mpr fun j ↦ ?_
  have hsub := ageClass_subset_Ici h j
  have hp_ae := mul_condClassDensity_ae_eq (fun a ha ↦ hp_nonneg a (hsub ha))
    (hp_int.mono_set hsub)
  have hq_ae := mul_condClassDensity_ae_eq (fun a ha ↦ hq_nonneg a (hsub ha))
    (hq_int.mono_set hsub)
  by_cases hP : classProb p h j = 0
  · filter_upwards [hp_ae, hq_ae] with a hap haq
    have hQ : classProb q h j = 0 := by rw [← hprob j, hP]
    simp only [hP, zero_mul] at hap
    simp only [hQ, zero_mul] at haq
    exact hap.symm.trans haq
  · filter_upwards [hp_ae, hq_ae, hcond j hP] with a hap haq hφ
    calc
      p a = classProb p h j * condClassDensity p h j a := hap.symm
      _ = classProb q h j * condClassDensity q h j a := by rw [hprob j, hφ]
      _ = q a := haq

/-! ### Exact continuous entropy reconstruction -/

/-- Per-class chain-rule identity decomposing `-∫_{I_j^(h)} p(a) * log (τ * p(a)) da` into the
between-class term `-P_j^(h) * log P_j^(h)` and the weighted within-class entropy
`P_j^(h) * C_j^(h)`. -/
theorem neg_setIntegral_mul_log_eq {τ : ℝ} {p : ℝ → ℝ} {h : ℝ} {j : ℕ} (hτ : 0 < τ)
    (hp_nonneg : ∀ a ∈ ageClass h j, 0 ≤ p a)
    (hp_int : IntegrableOn p (ageClass h j) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (ageClass h j) volume) :
    -∫ a in ageClass h j, p a * Real.log (τ * p a) =
      Real.negMulLog (classProb p h j) + classProb p h j * withinClassEntropy τ p h j := by
  by_cases hP : classProb p h j = 0
  · have hp0 : p =ᵐ[volume.restrict (ageClass h j)] 0 := by
      simpa only [translatedAgeClass_zero] using
        ae_zero_on_translatedAgeClass_of_prob_eq_zero (a₀ := 0)
          (by simpa only [translatedAgeClass_zero] using hp_nonneg)
          (by simpa only [translatedAgeClass_zero] using hp_int)
          (by simpa only [translatedClassProb_zero] using hP)
    have hlog0 : (fun a ↦ p a * Real.log (τ * p a)) =ᵐ[volume.restrict (ageClass h j)] 0 := by
      filter_upwards [hp0] with a ha
      simp [ha]
    rw [integral_eq_zero_of_ae hlog0, hP, Real.negMulLog_zero, zero_mul, add_zero, neg_zero]
  · have hpt : ∀ a : ℝ, p a * Real.log (τ * p a) =
        p a * Real.log (classProb p h j) +
          classProb p h j *
            (condClassDensity p h j a * Real.log (τ * condClassDensity p h j a)) := by
      intro a
      by_cases hpa : p a = 0
      · simp [hpa]
      · have hmul : τ * p a = classProb p h j * (τ * (p a / classProb p h j)) := by
          rw [mul_left_comm, mul_div_cancel₀ (p a) hP]
        have hfac : τ * (p a / classProb p h j) ≠ 0 :=
          mul_ne_zero hτ.ne' (div_ne_zero hpa hP)
        rw [condClassDensity_apply, hmul, Real.log_mul hP hfac, mul_add, ← mul_assoc,
          mul_div_cancel₀ (p a) hP]
    have hg₁ : IntegrableOn (fun a ↦ p a * Real.log (classProb p h j)) (ageClass h j) volume :=
      hp_int.mul_const (Real.log (classProb p h j))
    have hg₂ : IntegrableOn
        (fun a ↦ classProb p h j *
          (condClassDensity p h j a * Real.log (τ * condClassDensity p h j a)))
        (ageClass h j) volume := by
      refine IntegrableOn.congr_fun (hplog_int.sub hg₁) (fun a _ ↦ ?_) (measurableSet_ageClass h j)
      simp only [Pi.sub_apply]
      linarith [hpt a]
    have hsplit : (∫ a in ageClass h j, p a * Real.log (τ * p a)) =
        classProb p h j * Real.log (classProb p h j) +
          classProb p h j * (-withinClassEntropy τ p h j) := by
      rw [show (fun a ↦ p a * Real.log (τ * p a)) = _ from funext hpt,
        integral_add hg₁ hg₂, integral_mul_const, ← classProb_def, integral_const_mul,
        withinClassEntropy_def, neg_neg]
    rw [hsplit, Real.negMulLog]
    ring

private lemma hasSum_classProb_mul_withinClassEntropy {τ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p h j))) :
    HasSum (fun j ↦ classProb p h j * withinClassEntropy τ p h j)
      (cycleEntropy τ p - classShannonEntropy p h) := by
  have hiU := iUnion_ageClass hh
  have htot : HasSum (fun j ↦ -∫ a in ageClass h j, p a * Real.log (τ * p a))
      (cycleEntropy τ p) := by
    rw [cycleEntropy_def, ← hiU]
    refine (hasSum_integral_iUnion (measurableSet_ageClass h) (pairwiseDisjoint_ageClass h)
      ?_).neg
    rwa [hiU]
  have htot' : HasSum
      (fun j ↦ Real.negMulLog (classProb p h j) + classProb p h j * withinClassEntropy τ p h j)
      (cycleEntropy τ p) := by
    refine htot.congr_fun fun j ↦ ?_
    have hsub := ageClass_subset_Ici h j
    exact (neg_setIntegral_mul_log_eq hτ (fun a ha ↦ hp_nonneg a (hsub ha))
      (hp_int.mono_set hsub) (hplog_int.mono_set hsub)).symm
  have hsh : HasSum (fun j ↦ Real.negMulLog (classProb p h j)) (classShannonEntropy p h) := by
    rw [classShannonEntropy_def, discreteShannonEntropy_def]
    exact hS_sum.hasSum
  simpa only [add_sub_cancel_left] using htot'.sub hsh

/-- Under finite continuous and discrete entropies, the weighted within-class cycle entropies
`P_j^(h) * C_j^(h)` form a summable series. -/
theorem summable_classProb_mul_withinClassEntropy {τ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p h j))) :
    Summable (fun j ↦ classProb p h j * withinClassEntropy τ p h j) :=
  (hasSum_classProb_mul_withinClassEntropy hh hτ hp_nonneg hp_int hplog_int hS_sum).summable

/-- Exact decomposition of continuous cycle entropy into discrete class Shannon entropy plus the
probability-weighted sum of within-class cycle entropies. -/
theorem general_exact_entropy_reconstruction {τ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p h j))) :
    cycleEntropy τ p =
      classShannonEntropy p h + ∑' j : ℕ, classProb p h j * withinClassEntropy τ p h j := by
  have hsum :=
    (hasSum_classProb_mul_withinClassEntropy hh hτ hp_nonneg hp_int hplog_int hS_sum).tsum_eq
  linarith

/-- Reconstructed cycle entropy `reconstructedCycleEntropy τ p h` coincides identically with the
continuous cycle entropy `cycleEntropy τ p`. -/
theorem reconstructedCycleEntropy_eq {τ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p h j))) :
    reconstructedCycleEntropy τ p h = cycleEntropy τ p := by
  rw [reconstructedCycleEntropy_def,
    general_exact_entropy_reconstruction hh hτ hp_nonneg hp_int hplog_int hS_sum]

private lemma hasSum_translatedClassProb_mul_withinClassEntropy {a₀ τ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (ha₀ : 0 ≤ a₀) (hp_nonneg : ∀ a ∈ Ici a₀, 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (translatedClassProb a₀ p h j))) :
    HasSum (fun j ↦ translatedClassProb a₀ p h j * translatedWithinClassEntropy a₀ τ p h j)
      (cycleEntropy τ (fun u ↦ p (a₀ + u)) -
        discreteShannonEntropy (translatedClassProb a₀ p h)) := by
  have hp_sh_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ p (a₀ + u) := fun u hu ↦
    hp_nonneg (a₀ + u) (mem_Ici.mpr (by linarith [mem_Ici.mp hu]))
  have hp_sh_int : IntegrableOn (fun u ↦ p (a₀ + u)) (Ici 0) volume :=
    (integrableOn_Ici_shift_iff a₀ p).mpr (hp_int.mono_set (Ici_subset_Ici.mpr ha₀))
  have hplog_sh_int :
      IntegrableOn (fun u ↦ p (a₀ + u) * Real.log (τ * p (a₀ + u))) (Ici 0) volume :=
    (integrableOn_Ici_shift_iff a₀ (fun a ↦ p a * Real.log (τ * p a))).mpr
      (hplog_int.mono_set (Ici_subset_Ici.mpr ha₀))
  have hS_sh_sum : Summable (fun j ↦ Real.negMulLog (classProb (fun u ↦ p (a₀ + u)) h j)) := by
    simpa only [← translatedClassProb_eq_classProb_shift] using hS_sum
  have hsum := hasSum_classProb_mul_withinClassEntropy hh hτ hp_sh_nonneg hp_sh_int hplog_sh_int
    hS_sh_sum
  rw [classShannonEntropy_def, ← funext (translatedClassProb_eq_classProb_shift a₀ p h)] at hsum
  exact hsum.congr_fun fun j ↦ by
    rw [translatedClassProb_eq_classProb_shift, translatedWithinClassEntropy_eq_shift]

/-- Summability of the weighted within-class cycle entropies on a translated temporal grid
anchored at `a₀ ≥ 0`. -/
theorem summable_translatedClassProb_mul_withinClassEntropy {a₀ τ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (ha₀ : 0 ≤ a₀) (hp_nonneg : ∀ a ∈ Ici a₀, 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (translatedClassProb a₀ p h j))) :
    Summable
      (fun j ↦ translatedClassProb a₀ p h j * translatedWithinClassEntropy a₀ τ p h j) :=
  (hasSum_translatedClassProb_mul_withinClassEntropy hh hτ ha₀ hp_nonneg hp_int hplog_int
    hS_sum).summable

/-- Exact continuous cycle entropy decomposition on a translated temporal grid anchored at
`a₀ ≥ 0` when `p` vanishes almost everywhere on `[0, a₀)`. -/
theorem translated_exact_entropy_reconstruction {a₀ τ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hτ : 0 < τ) (ha₀ : 0 ≤ a₀) (hp_nonneg : ∀ a ∈ Ici a₀, 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hp_zero : ∀ᵐ a ∂volume.restrict (Ico 0 a₀), p a = 0)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (translatedClassProb a₀ p h j))) :
    cycleEntropy τ p =
      discreteShannonEntropy (translatedClassProb a₀ p h) +
        ∑' j : ℕ, translatedClassProb a₀ p h j * translatedWithinClassEntropy a₀ τ p h j := by
  have hlog_zero :
      ∀ᵐ a ∂volume.restrict (Ico 0 a₀), p a * Real.log (τ * p a) = 0 := by
    filter_upwards [hp_zero] with a ha
    simp [ha]
  have hS_eq : cycleEntropy τ p = cycleEntropy τ (fun u ↦ p (a₀ + u)) := by
    rw [cycleEntropy_def, cycleEntropy_def,
      setIntegral_Ici_zero_eq_Ici_of_ae_zero ha₀ hplog_int hlog_zero, setIntegral_Ici_shift]
  have hsum := (hasSum_translatedClassProb_mul_withinClassEntropy hh hτ ha₀ hp_nonneg hp_int
    hplog_int hS_sum).tsum_eq
  linarith

/-! ### Exact reconstruction of generation time -/

/-- Conditional mean reproductive age equals the integral of `a * φ_j^(h)(a)` over `I_j^(h)`. -/
theorem condMeanAge_eq_integral_condClassDensity (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    condMeanAge p h j = ∫ a in ageClass h j, a * condClassDensity p h j a := by
  rw [condMeanAge_def, ← integral_div]
  congr 1
  ext a
  rw [condClassDensity_apply, mul_div_assoc]

/-- Conditional mean reproductive age on a translated class equals the integral of
`a * φ_j^(h, a₀)(a)` over `I_j^(h, a₀)`. -/
theorem translatedCondMeanAge_eq_integral_condClassDensity (a₀ : ℝ) (p : ℝ → ℝ) (h : ℝ) (j : ℕ) :
    translatedCondMeanAge a₀ p h j =
      ∫ a in translatedAgeClass a₀ h j, a * translatedCondClassDensity a₀ p h j a := by
  rw [translatedCondMeanAge_def, ← integral_div]
  congr 1
  ext a
  rw [translatedCondClassDensity_apply, mul_div_assoc]

/-- On each translated age class where `p` is nonnegative and integrable, the product
`translatedClassProb a₀ p h j * translatedCondMeanAge a₀ p h j` equals the first-moment
integral `∫ a in translatedAgeClass a₀ h j, a * p a`. -/
theorem translatedClassProb_mul_condMeanAge_eq {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ} {j : ℕ}
    (hp_nonneg : ∀ a ∈ translatedAgeClass a₀ h j, 0 ≤ p a)
    (hp_int : IntegrableOn p (translatedAgeClass a₀ h j) volume) :
    translatedClassProb a₀ p h j * translatedCondMeanAge a₀ p h j =
      ∫ a in translatedAgeClass a₀ h j, a * p a := by
  by_cases hP : translatedClassProb a₀ p h j = 0
  · have hp0 := ae_zero_on_translatedAgeClass_of_prob_eq_zero hp_nonneg hp_int hP
    have hap0 : (fun a ↦ a * p a) =ᵐ[volume.restrict (translatedAgeClass a₀ h j)] 0 := by
      filter_upwards [hp0] with a ha
      simp [ha]
    rw [hP, zero_mul, integral_eq_zero_of_ae hap0]
  · rw [translatedCondMeanAge_def, mul_div_cancel₀ _ hP]

/-- On each age class where `p` is nonnegative and integrable, the product
`classProb p h j * condMeanAge p h j` equals `∫ a in ageClass h j, a * p a`. -/
theorem classProb_mul_condMeanAge_eq {p : ℝ → ℝ} {h : ℝ} {j : ℕ}
    (hp_nonneg : ∀ a ∈ ageClass h j, 0 ≤ p a)
    (hp_int : IntegrableOn p (ageClass h j) volume) :
    classProb p h j * condMeanAge p h j = ∫ a in ageClass h j, a * p a := by
  simpa only [translatedAgeClass_zero, translatedClassProb_zero, translatedCondMeanAge_zero]
    using translatedClassProb_mul_condMeanAge_eq (a₀ := 0)
      (by simpa only [translatedAgeClass_zero] using hp_nonneg)
      (by simpa only [translatedAgeClass_zero] using hp_int)

private lemma hasSum_classProb_mul_condMeanAge {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    HasSum (fun j ↦ classProb p h j * condMeanAge p h j) (generationTime p) := by
  have hiU := iUnion_ageClass hh
  rw [generationTime_def, ← hiU]
  have hsum := hasSum_integral_iUnion (measurableSet_ageClass h) (pairwiseDisjoint_ageClass h)
    (by rwa [hiU])
  refine hsum.congr_fun fun j ↦ ?_
  have hsub := ageClass_subset_Ici h j
  exact classProb_mul_condMeanAge_eq (fun a ha ↦ hp_nonneg a (hsub ha))
    (hp_int.mono_set hsub)

/-- For `h > 0` and a nonnegative integrable density `p` with integrable first moment on
`[0, ∞)`, the series `∑' j, classProb p h j * condMeanAge p h j` is summable. -/
theorem summable_classProb_mul_condMeanAge {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    Summable (fun j ↦ classProb p h j * condMeanAge p h j) :=
  (hasSum_classProb_mul_condMeanAge hh hp_nonneg hp_int hap_int).summable

/-- Exact reconstruction of generation time from age-class probabilities and conditional mean
reproductive ages: `T = ∑' j, P_j^(h) * ā_j^(h)`. -/
theorem generation_time_exact_invariance {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    generationTime p = ∑' j : ℕ, classProb p h j * condMeanAge p h j :=
  (hasSum_classProb_mul_condMeanAge hh hp_nonneg hp_int hap_int).tsum_eq.symm

/-- Reconstructed generation time `reconstructedGenerationTime p h` equals the continuous
generation time `generationTime p`. -/
theorem reconstructedGenerationTime_eq {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    reconstructedGenerationTime p h = generationTime p := by
  rw [reconstructedGenerationTime_def,
    ← generation_time_exact_invariance hh hp_nonneg hp_int hap_int]

private lemma hasSum_translatedClassProb_mul_condMeanAge {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (ha₀ : 0 ≤ a₀) (hp_nonneg : ∀ a ∈ Ici a₀, 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    HasSum (fun j ↦ translatedClassProb a₀ p h j * translatedCondMeanAge a₀ p h j)
      (∫ a in Ici a₀, a * p a) := by
  have hap_a₀ : IntegrableOn (fun a ↦ a * p a) (Ici a₀) volume :=
    hap_int.mono_set (Ici_subset_Ici.mpr ha₀)
  have hiU := iUnion_translatedAgeClass a₀ hh
  rw [← hiU] at hap_a₀ ⊢
  have hsum := hasSum_integral_iUnion (measurableSet_translatedAgeClass a₀ h)
    (pairwiseDisjoint_translatedAgeClass a₀ h) hap_a₀
  refine hsum.congr_fun fun j ↦ ?_
  have hsub : translatedAgeClass a₀ h j ⊆ Ici (0 : ℝ) :=
    (translatedAgeClass_subset_Ici a₀ h j).trans (Ici_subset_Ici.mpr ha₀)
  exact translatedClassProb_mul_condMeanAge_eq
    (fun a ha ↦ hp_nonneg a (translatedAgeClass_subset_Ici a₀ h j ha))
    (hp_int.mono_set hsub)

/-- Summability of `∑' j, translatedClassProb a₀ p h j * translatedCondMeanAge a₀ p h j` for
`h > 0` and `a₀ ≥ 0`. -/
theorem summable_translatedClassProb_mul_condMeanAge {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (ha₀ : 0 ≤ a₀) (hp_nonneg : ∀ a ∈ Ici a₀, 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    Summable (fun j ↦ translatedClassProb a₀ p h j * translatedCondMeanAge a₀ p h j) :=
  (hasSum_translatedClassProb_mul_condMeanAge hh ha₀ hp_nonneg hp_int hap_int).summable

/-- Exact reconstruction of generation time on a translated temporal grid anchored at `a₀ ≥ 0`
when `p` vanishes almost everywhere on `[0, a₀)`. -/
theorem translated_generation_time_exact_invariance {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (ha₀ : 0 ≤ a₀) (hp_nonneg : ∀ a ∈ Ici a₀, 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume)
    (hp_zero : ∀ᵐ a ∂volume.restrict (Ico 0 a₀), p a = 0) :
    generationTime p =
      ∑' j : ℕ, translatedClassProb a₀ p h j * translatedCondMeanAge a₀ p h j := by
  have hap_zero : ∀ᵐ a ∂volume.restrict (Ico 0 a₀), a * p a = 0 := by
    filter_upwards [hp_zero] with a ha
    simp [ha]
  rw [generationTime_def, setIntegral_Ici_zero_eq_Ici_of_ae_zero ha₀ hap_int hap_zero]
  exact (hasSum_translatedClassProb_mul_condMeanAge hh ha₀ hp_nonneg hp_int hap_int).tsum_eq.symm

/-! ### Representative-age displacements, class units, and reproductive potential -/

/-- On any translated class with positive probability mass, the conditional mean age decomposes
as representative age plus mean within-class displacement. -/
theorem translatedCondMeanAge_eq_add_displacement {a₀ : ℝ} {p : ℝ → ℝ} {h : ℝ}
    {aRep : ℕ → ℝ} {j : ℕ} (hP : 0 < translatedClassProb a₀ p h j)
    (hp_int : IntegrableOn p (translatedAgeClass a₀ h j) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (translatedAgeClass a₀ h j) volume) :
    translatedCondMeanAge a₀ p h j =
      aRep j + translatedWithinClassDisplacement a₀ p h aRep j := by
  have hφ_int : IntegrableOn (translatedCondClassDensity a₀ p h j)
      (translatedAgeClass a₀ h j) volume := by
    rw [translatedCondClassDensity_def]
    exact hp_int.div_const _
  have haφ_int : IntegrableOn (fun a ↦ a * translatedCondClassDensity a₀ p h j a)
      (translatedAgeClass a₀ h j) volume := by
    refine IntegrableOn.congr_fun (hap_int.div_const (translatedClassProb a₀ p h j))
      (fun a _ ↦ ?_) (measurableSet_translatedAgeClass a₀ h j)
    rw [translatedCondClassDensity_apply, mul_div_assoc]
  rw [translatedWithinClassDisplacement_def]
  have hfun : (fun a ↦ (a - aRep j) * translatedCondClassDensity a₀ p h j a) =
      fun a ↦ a * translatedCondClassDensity a₀ p h j a -
        aRep j * translatedCondClassDensity a₀ p h j a := by
    ext a; ring
  rw [hfun, integral_sub haφ_int (hφ_int.const_mul (aRep j)),
    ← translatedCondMeanAge_eq_integral_condClassDensity, integral_const_mul,
    integral_translatedCondClassDensity_eq_one hP.ne']
  ring

/-- On any age class with positive probability mass, the conditional mean age decomposes as
`condMeanAge p h j = aRep j + withinClassDisplacement p h aRep j`. -/
theorem condMeanAge_eq_add_withinClassDisplacement {p : ℝ → ℝ} {h : ℝ} {aRep : ℕ → ℝ} {j : ℕ}
    (hP : 0 < classProb p h j) (hp_int : IntegrableOn p (ageClass h j) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (ageClass h j) volume) :
    condMeanAge p h j = aRep j + withinClassDisplacement p h aRep j := by
  simpa only [translatedCondMeanAge_zero, translatedWithinClassDisplacement_zero] using
    translatedCondMeanAge_eq_add_displacement (a₀ := 0) (aRep := aRep)
      (by simpa only [translatedClassProb_zero] using hP)
      (by simpa only [translatedAgeClass_zero] using hp_int)
      (by simpa only [translatedAgeClass_zero] using hap_int)

private lemma classProb_mul_add_withinClassDisplacement_eq {p : ℝ → ℝ} {h : ℝ}
    (aRep : ℕ → ℝ) (j : ℕ) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    classProb p h j * (aRep j + withinClassDisplacement p h aRep j) =
      classProb p h j * condMeanAge p h j := by
  by_cases hP : classProb p h j = 0
  · simp [hP]
  · have hP_pos : 0 < classProb p h j :=
      lt_of_le_of_ne (classProb_nonneg hp_nonneg h j) (Ne.symm hP)
    have hsub := ageClass_subset_Ici h j
    rw [← condMeanAge_eq_add_withinClassDisplacement hP_pos (hp_int.mono_set hsub)
      (hap_int.mono_set hsub)]

/-- Summability of `∑' j, classProb p h j * (aRep j + withinClassDisplacement p h aRep j)`. -/
theorem summable_classProb_mul_add_withinClassDisplacement {p : ℝ → ℝ} {h : ℝ}
    (aRep : ℕ → ℝ) (hh : 0 < h) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    Summable (fun j ↦ classProb p h j * (aRep j + withinClassDisplacement p h aRep j)) :=
  (summable_classProb_mul_condMeanAge hh hp_nonneg hp_int hap_int).congr fun j ↦
    (classProb_mul_add_withinClassDisplacement_eq aRep j hp_nonneg hp_int hap_int).symm

/-- Exact partition representation of generation time in terms of representative class ages and
mean within-class displacements: `T = ∑' j, P_j^(h) * (a_j^rep + δ_j^(h))`. -/
theorem generationTime_eq_tsum_add_withinClassDisplacement {p : ℝ → ℝ} {h : ℝ}
    (aRep : ℕ → ℝ) (hh : 0 < h) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    generationTime p =
      ∑' j : ℕ, classProb p h j * (aRep j + withinClassDisplacement p h aRep j) := by
  rw [generation_time_exact_invariance hh hp_nonneg hp_int hap_int]
  congr 1
  ext j
  exact (classProb_mul_add_withinClassDisplacement_eq aRep j hp_nonneg hp_int hap_int).symm

/-- Exact finite-partition representation of evolutionary entropy in physical time units using
representative class ages and mean within-class displacements. -/
theorem evolutionaryEntropy_eq_div_tsum_add_withinClassDisplacement {τ : ℝ} {p : ℝ → ℝ}
    {h : ℝ} (aRep : ℕ → ℝ) (hh : 0 < h) (hτ : 0 < τ)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p h j))) :
    evolutionaryEntropy τ p =
      (classShannonEntropy p h + ∑' j : ℕ, classProb p h j * withinClassEntropy τ p h j) /
        ∑' j : ℕ, classProb p h j * (aRep j + withinClassDisplacement p h aRep j) := by
  rw [evolutionaryEntropy_def,
    general_exact_entropy_reconstruction hh hτ hp_nonneg hp_int hplog_int hS_sum,
    generationTime_eq_tsum_add_withinClassDisplacement aRep hh hp_nonneg hp_int hap_int]

/-- Summability of the class-unit generation-time series `classUnitGenerationTime p h nRep`. -/
theorem summable_classUnitGenerationTime {p : ℝ → ℝ} {h : ℝ} (nRep : ℕ → ℝ) (hh : 0 < h)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    Summable (fun j ↦ classProb p h j *
      (nRep j + withinClassDisplacement p h (fun k ↦ h * nRep k) j / h)) := by
  have hsum := (summable_classProb_mul_condMeanAge hh hp_nonneg hp_int hap_int).mul_left (1 / h)
  refine hsum.congr fun j ↦ ?_
  rw [← classProb_mul_add_withinClassDisplacement_eq (fun k ↦ h * nRep k) j hp_nonneg
    hp_int hap_int]
  have hh0 : h ≠ 0 := hh.ne'
  field_simp [hh0]

/-- Physical generation time equals mesh width times generation time in class units:
`h * classUnitGenerationTime p h nRep = generationTime p`. -/
theorem mul_classUnitGenerationTime_eq {p : ℝ → ℝ} {h : ℝ} (nRep : ℕ → ℝ) (hh : 0 < h)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    h * classUnitGenerationTime p h nRep = generationTime p := by
  rw [classUnitGenerationTime_def, ← tsum_mul_left,
    generationTime_eq_tsum_add_withinClassDisplacement (fun k ↦ h * nRep k) hh hp_nonneg
      hp_int hap_int]
  congr 1
  ext j
  have hh0 : h ≠ 0 := hh.ne'
  field_simp [hh0]

/-- Every nonnegative density on `[0, ∞)` with nonzero integral and integrable first moment has
strictly positive generation time. -/
theorem generationTime_pos {p : ℝ → ℝ} (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_ne : ∫ a in Ici (0 : ℝ), p a ≠ 0)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    0 < generationTime p := by
  have hge : 0 ≤ generationTime p := by
    rw [generationTime_def]
    exact setIntegral_nonneg measurableSet_Ici fun a ha ↦
      mul_nonneg (mem_Ici.mp ha) (hp_nonneg a ha)
  refine lt_of_le_of_ne hge fun hzero ↦ hp_ne ?_
  rw [generationTime_def] at hzero
  have hap0 : (fun a ↦ a * p a) =ᵐ[volume.restrict (Ici (0 : ℝ))] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ici fun a ha ↦
        mul_nonneg (mem_Ici.mp ha) (hp_nonneg a ha)) hap_int).mp hzero.symm
  have ha_ne : ∀ᵐ a ∂volume.restrict (Ici (0 : ℝ)), a ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff])
  have hp0 : p =ᵐ[volume.restrict (Ici (0 : ℝ))] 0 := by
    filter_upwards [hap0, ha_ne] with a hap hne
    exact (mul_eq_zero.mp hap).resolve_left hne
  exact integral_eq_zero_of_ae hp0

/-- For `h > 0`, any nonnegative integrable density on `[0, ∞)` with nonzero integral and
integrable first moment has strictly positive `classUnitGenerationTime`. -/
theorem classUnitGenerationTime_pos {p : ℝ → ℝ} {h : ℝ} (nRep : ℕ → ℝ) (hh : 0 < h)
    (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hp_ne : ∫ a in Ici (0 : ℝ), p a ≠ 0)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    0 < classUnitGenerationTime p h nRep := by
  have hT := generationTime_pos hp_nonneg hp_ne hap_int
  rw [← mul_classUnitGenerationTime_eq nRep hh hp_nonneg hp_int hap_int] at hT
  exact pos_of_mul_pos_right hT hh.le

/-- Reconstructed evolutionary entropy `(1 / h) * (S_h^rec / T_h^class)` equals the continuous
evolutionary entropy `evolutionaryEntropy τ p`. -/
theorem reconstructedEvolutionaryEntropy_eq {τ : ℝ} {p : ℝ → ℝ} {h : ℝ} (nRep : ℕ → ℝ)
    (hh : 0 < h) (hτ : 0 < τ) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p h j))) :
    reconstructedEvolutionaryEntropy τ p h nRep = evolutionaryEntropy τ p := by
  rw [reconstructedEvolutionaryEntropy_def, div_mul_div_comm, one_mul,
    reconstructedCycleEntropy_eq hh hτ hp_nonneg hp_int hplog_int hS_sum,
    mul_classUnitGenerationTime_eq nRep hh hp_nonneg hp_int hap_int, evolutionaryEntropy_def]

/-- Reconstructed potential `reconstructedPotential τ r p h nRep` equals
`r - evolutionaryEntropy τ p`. -/
theorem reconstructedPotential_eq_sub_evolutionaryEntropy {τ r : ℝ} {p : ℝ → ℝ} {h : ℝ}
    (nRep : ℕ → ℝ) (hh : 0 < h) (hτ : 0 < τ) (hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hp_int : IntegrableOn p (Ici 0) volume)
    (hap_int : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume)
    (hplog_int : IntegrableOn (fun a ↦ p a * Real.log (τ * p a)) (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb p h j))) :
    reconstructedPotential τ r p h nRep = r - evolutionaryEntropy τ p := by
  rw [reconstructedPotential_def,
    reconstructedCycleEntropy_eq hh hτ hp_nonneg hp_int hplog_int hS_sum,
    mul_classUnitGenerationTime_eq nRep hh hp_nonneg hp_int hap_int, evolutionaryEntropy_def]

/-- Exact reconstruction of reproductive potential: when the temporal partition retains the
Euler–Lotka rate `r` of a nonnegative reproductive schedule `V`, `reconstructedPotential`
recovers the continuous reproductive potential `reproductivePotential`. -/
theorem potential_exact_reconstruction {τ r : ℝ} {V : ℝ → ℝ} {h : ℝ} (nRep : ℕ → ℝ)
    (hh : 0 < h) (hτ : 0 < τ) (hV_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hr : IsEulerLotkaRate V r)
    (hap_int : IntegrableOn (fun a ↦ a * reproductiveDensity V r a) (Ici 0) volume)
    (hplog_int : IntegrableOn
      (fun a ↦ reproductiveDensity V r a * Real.log (τ * reproductiveDensity V r a))
      (Ici 0) volume)
    (hS_sum : Summable (fun j ↦ Real.negMulLog (classProb (reproductiveDensity V r) h j))) :
    reconstructedPotential τ r (reproductiveDensity V r) h nRep =
      reproductivePotential τ V (reproductiveDensity V r) := by
  have hp_nonneg : ∀ a ∈ Ici (0 : ℝ), 0 ≤ reproductiveDensity V r a := fun a ha ↦ by
    rw [reproductiveDensity_apply]
    exact mul_nonneg (Real.exp_pos _).le (hV_nonneg a ha)
  have hp_int : IntegrableOn (reproductiveDensity V r) (Ici 0) volume := by
    rw [reproductiveDensity_def]
    exact (isEulerLotkaRate_iff.mp hr).1
  have hp_one : ∫ a in Ici (0 : ℝ), reproductiveDensity V r a = 1 := by
    rw [reproductiveDensity_def]
    exact (isEulerLotkaRate_iff.mp hr).2
  have hT_pos : 0 < generationTime (reproductiveDensity V r) :=
    generationTime_pos hp_nonneg (by rw [hp_one]; exact one_ne_zero) hap_int
  rw [reconstructedPotential_eq_sub_evolutionaryEntropy nRep hh hτ hp_nonneg hp_int hap_int
    hplog_int hS_sum]
  have hpt : ∀ a : ℝ, reproductiveDensity V r a * Real.log (τ * V a) =
      r * (a * reproductiveDensity V r a) +
        reproductiveDensity V r a * Real.log (τ * reproductiveDensity V r a) := by
    intro a
    by_cases hVa : V a = 0
    · simp [hVa]
    · have hmul : τ * V a = Real.exp (r * a) * (τ * reproductiveDensity V r a) := by
        have hexp : r * a + -r * a = 0 := by ring
        rw [reproductiveDensity_apply]
        calc
          τ * V a = τ * ((Real.exp (r * a) * Real.exp (-r * a)) * V a) := by
            rw [← Real.exp_add, hexp, Real.exp_zero, one_mul]
          _ = Real.exp (r * a) * (τ * (Real.exp (-r * a) * V a)) := by ring
      have hfac : τ * reproductiveDensity V r a ≠ 0 := by
        rw [reproductiveDensity_apply]
        exact mul_ne_zero hτ.ne' (mul_ne_zero (Real.exp_ne_zero _) hVa)
      rw [hmul, Real.log_mul (Real.exp_ne_zero _) hfac, Real.log_exp]
      ring
  rw [reproductivePotential_def, show (fun a ↦ reproductiveDensity V r a * Real.log (τ * V a)) = _
      from funext hpt, integral_add (hap_int.const_mul r) hplog_int, integral_const_mul,
    ← generationTime_def, evolutionaryEntropy_def, cycleEntropy_def, add_div,
    mul_div_cancel_right₀ r hT_pos.ne', neg_div, sub_neg_eq_add]

end Papers.arxiv_2610_15466
