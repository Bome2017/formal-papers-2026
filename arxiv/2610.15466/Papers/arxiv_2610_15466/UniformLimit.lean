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

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2610_15466.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Papers.arxiv_2610_15466.ContinuousScale
import Papers.arxiv_2610_15466.MeshRefinement
import Papers.arxiv_2610_15466.TemporalAggregation

/-! # Unresolved Within-Class Structure, Logarithmic Correction, and Continuous Limit

Piecewise uniform reconstruction, within-class and global Kullback–Leibler divergence identities,
nested-mesh error monotonicity, and fine-mesh continuous limits of corrected discrete entropy,
midpoint generation time, evolutionary entropy, and reproductive potential (`arXiv:2610.15466v1`)
under standard Lean axioms.

## Main declarations
`uniformReconstruction_eq_on_ageClass`, `integral_uniformReconstruction`,
`cycleEntropy_uniformReconstruction`, `withinClassKLDefect_eq`, `withinClassKLDefect_eq_zero_iff`,
`corrected_entropy_exact_defect`, `corrected_entropy_eq_ageDensityKLDiv`,
`klDiv_ageDensityMeasure_uniformReconstruction`,
`ageDensityKLDiv_uniformReconstruction_le_of_nested`,
`cycleEntropy_eq_classShannonEntropy_add_log_iff`, `tendstoUniformlyOn_uniformReconstruction`,
`tendsto_corrected_entropy_continuous_limit`, `abs_midpointGenerationTime_sub_le`,
`tendsto_uniformEvolutionaryEntropy`, `tendsto_uniformPotential`, `triangularAgeDensity_properties`.

## Source correspondence
`temporal_invariance_theory_REV_SUBMISSION_CLEAN.tex`
(`arXiv:2610.15466v1`): `\label{sec:unresolved_within_class_structure}`,
`\label{app:potential_proofs}`.

## Formalization Notes
None. -/

public section
namespace Papers.arxiv_2610_15466
open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Piecewise uniform reconstruction and reconstructed cycle entropy -/

private lemma ageClass_subset_Ici {h : ℝ} (hh : 0 ≤ h) (j : ℕ) : ageClass h j ⊆ Ici (0 : ℝ) :=
  fun _ ha ↦ mem_Ici.mpr ((mul_nonneg (Nat.cast_nonneg j) hh).trans (mem_ageClass_iff.mp ha).1)
private lemma volume_ageClass_ne_top (h : ℝ) (j : ℕ) : volume (ageClass h j) ≠ ⊤ :=
  (ageClass_def h j ▸ measure_Ico_lt_top).ne
private lemma mem_ageClass_floor {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) :
    a ∈ ageClass h (Nat.floor (a / h)) :=
  mem_ageClass_iff.mpr ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ha hh.le)),
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (a / h))⟩
private lemma integrableOn_of_integral_eq_one {p : ℝ → ℝ} (hp : ∫ a in Ici (0 : ℝ), p a = 1) :
    IntegrableOn p (Ici 0) volume := by
  by_contra h; rw [IntegrableOn] at h; exact zero_ne_one (integral_undef h ▸ hp)
private lemma integrableOn_and_integral_eq_tsum_of_nonneg {g : ℝ → ℝ} {c : ℕ → ℝ} {h : ℝ}
    (hh : 0 < h) (hg0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ g a) (hc : Summable c)
    (hterm : ∀ j : ℕ, IntegrableOn g (ageClass h j) volume ∧ ∫ a in ageClass h j, g a = c j) :
    IntegrableOn g (Ici 0) volume ∧ ∫ a in Ici (0 : ℝ), g a = ∑' j : ℕ, c j := by
  have hint : IntegrableOn g (Ici 0) volume := by
    rw [← iUnion_ageClass hh]
    refine integrableOn_iUnion_of_summable_integral_norm (fun j ↦ (hterm j).1) (hc.congr fun j ↦ ?_)
    rw [← (hterm j).2]; exact setIntegral_congr_fun (measurableSet_ageClass h j) fun a ha ↦
      (Real.norm_of_nonneg (hg0 a (ageClass_subset_Ici hh.le j ha))).symm
  have hiU := iUnion_ageClass hh
  have htot := hasSum_integral_iUnion (measurableSet_ageClass h) (pairwiseDisjoint_ageClass h)
    (by rwa [hiU] : IntegrableOn g (⋃ j, ageClass h j) volume)
  rw [hiU] at htot; exact ⟨hint, ((htot.congr_fun fun j ↦ ((hterm j).2).symm).tsum_eq).symm⟩
/-- On `ageClass h j` (`0 < h`), `uniformReconstruction p h` equals `classProb p h j / h`. -/
theorem uniformReconstruction_eq_on_ageClass (p : ℝ → ℝ) {h a : ℝ} {j : ℕ} (hh : 0 < h)
    (ha : a ∈ ageClass h j) : uniformReconstruction p h a = classProb p h j / h := by
  have ha0 : 0 ≤ a := ageClass_subset_Ici hh.le j ha; rw [mem_ageClass_iff] at ha
  have hfl := (Nat.floor_eq_iff (div_nonneg ha0 hh.le)).mpr
    ⟨(le_div_iff₀ hh).mpr ha.1, (div_lt_iff₀ hh).mpr ha.2⟩
  simp only [uniformReconstruction_apply, ha0, ↓reduceIte, hfl]
/-- If `0 < h` and `p ≥ 0` on `[0, ∞)`, then `uniformReconstruction p h ≥ 0` on `ℝ`. -/
theorem uniformReconstruction_nonneg {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (a : ℝ) : 0 ≤ uniformReconstruction p h a := by
  rw [uniformReconstruction_apply]; split_ifs with ha
  · exact div_nonneg (classProb_nonneg hp0 h (Nat.floor (a / h))) hh.le
  · exact le_rfl
/-- The piecewise constant density `uniformReconstruction p h` is Borel measurable on `ℝ`. -/
theorem measurable_uniformReconstruction (p : ℝ → ℝ) (h : ℝ) :
    Measurable (uniformReconstruction p h) :=
  uniformReconstruction_def p h ▸ Measurable.ite measurableSet_Ici
    ((measurable_of_countable fun j : ℕ ↦ classProb p h j / h).comp
      (Nat.measurable_floor.comp (measurable_id.div_const h))) measurable_const
/-- Integrating `uniformReconstruction p h` (`0 < h`) over `ageClass h j` recovers `P_j^(h)`. -/
theorem integral_uniformReconstruction_ageClass (p : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (j : ℕ) :
    ∫ a in ageClass h j, uniformReconstruction p h a = classProb p h j := by
  rw [setIntegral_congr_fun (measurableSet_ageClass h j)
    (fun a ha ↦ uniformReconstruction_eq_on_ageClass p hh ha),
    setIntegral_const, volume_ageClass hh.le j, smul_eq_mul, mul_div_cancel₀ _ hh.ne']
private lemma integrableOn_uniformReconstruction {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume) :
    IntegrableOn (uniformReconstruction p h) (Ici 0) volume ∧
      ∫ a in Ici (0 : ℝ), uniformReconstruction p h a = ∑' j : ℕ, classProb p h j :=
  integrableOn_and_integral_eq_tsum_of_nonneg hh (fun a _ ↦ uniformReconstruction_nonneg hh hp0 a)
    (hasSum_classProb hh hpi).summable fun j ↦ ⟨IntegrableOn.congr_fun
      (integrableOn_const (C := classProb p h j / h) (hs := volume_ageClass_ne_top h j))
      (fun a ha ↦ (uniformReconstruction_eq_on_ageClass p hh ha).symm) (measurableSet_ageClass h j),
      integral_uniformReconstruction_ageClass p hh j⟩
/-- `uniformReconstruction p h` (`0 < h`) has the same integral over `[0, ∞)` as `p`. -/
theorem integral_uniformReconstruction {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume) :
    ∫ a in Ici (0 : ℝ), uniformReconstruction p h a = ∫ a in Ici (0 : ℝ), p a :=
  (integrableOn_uniformReconstruction hh hp0 hpi).2.trans (hasSum_classProb hh hpi).tsum_eq
/-- `ageDensityMeasure (uniformReconstruction p h)` is a probability measure when `∫ p = 1`. -/
theorem isProbabilityMeasure_ageDensityMeasure_uniformReconstruction {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp1 : ∫ a in Ici (0 : ℝ), p a = 1) :
    IsProbabilityMeasure (ageDensityMeasure (uniformReconstruction p h)) :=
  isProbabilityMeasure_ageDensityMeasure (fun a _ ↦ uniformReconstruction_nonneg hh hp0 a)
    ((integral_uniformReconstruction hh hp0 (integrableOn_of_integral_eq_one hp1)).trans hp1)
private lemma mul_log_div_eq_neg_negMulLog_sub {P h : ℝ} (hh : 0 < h) :
    P * Real.log (P / h) = -Real.negMulLog P - P * Real.log h := by
  by_cases hP : P = 0; · simp [hP]
  rw [Real.log_div hP hh.ne', Real.negMulLog]; ring
private lemma hasSum_mul_log_uniformReconstruction {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    IntegrableOn (fun a ↦ uniformReconstruction p h a * Real.log (uniformReconstruction p h a))
      (Ici 0) volume ∧
      HasSum (fun j : ℕ ↦ -Real.negMulLog (classProb p h j) - classProb p h j * Real.log h)
        (∫ a in Ici (0 : ℝ),
          uniformReconstruction p h a * Real.log (uniformReconstruction p h a)) := by
  let F : ℝ → ℝ := fun x ↦ x * Real.log x
  have hstep : ∀ (G : ℝ → ℝ) (j : ℕ),
      ∫ a in ageClass h j, G (uniformReconstruction p h a) = h * G (classProb p h j / h) :=
    fun G j ↦ by rw [setIntegral_congr_fun (measurableSet_ageClass h j)
      (g := fun _ ↦ G (classProb p h j / h))
      (fun a ha ↦ congrArg G (uniformReconstruction_eq_on_ageClass p hh ha)),
      setIntegral_const, volume_ageClass hh.le j, smul_eq_mul]
  have hsum : Summable fun j : ℕ ↦ h * ‖F (classProb p h j / h)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hh.le (norm_nonneg _)) (fun j ↦ by
      have h1 : h * ‖F (classProb p h j / h)‖ =
          ‖classProb p h j * Real.log (classProb p h j / h)‖ := by
        dsimp only [F]; nth_rw 1 [← Real.norm_of_nonneg hh.le]; rw [← norm_mul]
        congr 1; field_simp [hh.ne']
      rw [h1, mul_log_div_eq_neg_negMulLog_sub hh]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_neg, Real.norm_eq_abs (_ * _), abs_mul,
        abs_of_nonneg (classProb_nonneg hp0 h j), mul_comm]))
      (hSs.norm.add ((hasSum_classProb hh hpi).summable.mul_left |Real.log h|))
  have hint : IntegrableOn (fun a ↦ F (uniformReconstruction p h a)) (Ici 0) volume :=
    iUnion_ageClass hh ▸ integrableOn_iUnion_of_summable_integral_norm
      (fun j ↦ IntegrableOn.congr_fun (integrableOn_const (hs := volume_ageClass_ne_top h j))
        (fun a ha ↦ congrArg F (uniformReconstruction_eq_on_ageClass p hh ha).symm)
        (measurableSet_ageClass h j)) (hsum.congr fun j ↦ (hstep (fun x ↦ ‖F x‖) j).symm)
  have hiU := iUnion_ageClass hh
  have htot := hasSum_integral_iUnion (measurableSet_ageClass h) (pairwiseDisjoint_ageClass h)
    (by rwa [hiU] : IntegrableOn (fun a ↦ F (uniformReconstruction p h a)) _ volume)
  rw [hiU] at htot; refine ⟨hint, htot.congr_fun fun j ↦ ?_⟩
  rw [hstep F j]; dsimp only [F]; rw [← mul_log_div_eq_neg_negMulLog_sub hh]; field_simp [hh.ne']
/-- Cycle entropy of the piecewise uniform reconstruction: `S_h^unif = S_h + log h`. -/
theorem cycleEntropy_uniformReconstruction {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1) (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    cycleEntropy 1 (uniformReconstruction p h) = classShannonEntropy p h + Real.log h := by
  have htot := (hasSum_mul_log_uniformReconstruction hh hp0 hpi hSs).2.neg
  have h2 : HasSum (fun j ↦ classProb p h j * Real.log h) (Real.log h) := by
    simpa only [hp1, one_mul] using (hasSum_classProb hh hpi).mul_right (Real.log h)
  rw [cycleEntropy_def]; simp only [one_mul]
  exact (htot.congr_fun fun j ↦ by ring).unique
    ((classShannonEntropy_def p h ▸ discreteShannonEntropy_def (classProb p h) ▸ hSs.hasSum).add h2)
/-- If `p =ᵐ P_j^(h) / h` on a non-empty class `ageClass h j`, then `s_j^(h) = log h`. -/
theorem withinClassEntropy_of_ae_eq_uniform {p : ℝ → ℝ} {h : ℝ} {j : ℕ} (hh : 0 < h)
    (hP : 0 < classProb p h j)
    (hunif : p =ᵐ[volume.restrict (ageClass h j)] fun _ ↦ classProb p h j / h) :
    withinClassEntropy 1 p h j = Real.log h := by
  have hae : (fun a ↦ condClassDensity p h j a * Real.log (1 * condClassDensity p h j a))
      =ᵐ[volume.restrict (ageClass h j)] fun _ ↦ (1 / h) * Real.log (1 / h) := by
    filter_upwards [hunif] with a ha
    rw [condClassDensity_apply, ha, div_right_comm, div_self hP.ne', one_mul]
  rw [withinClassEntropy_def, integral_congr_ae hae, setIntegral_const, volume_ageClass hh.le j,
    smul_eq_mul, ← mul_assoc, mul_one_div_cancel hh.ne', one_mul, one_div, Real.log_inv, neg_neg]
/-- If `p =ᵐ P_j^(h) / h` on every temporal class, then `cycleEntropy 1 p = S_h + log h`. -/
theorem cycleEntropy_of_ae_eq_uniform {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1) (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j))
    (hunif : ∀ j : ℕ, p =ᵐ[volume.restrict (ageClass h j)] fun _ ↦ classProb p h j / h) :
    cycleEntropy 1 p = classShannonEntropy p h + Real.log h := by
  have hp_ae : p =ᵐ[volume.restrict (Ici (0 : ℝ))] uniformReconstruction p h := by
    rw [← iUnion_ageClass hh]; refine (ae_restrict_iUnion_iff (ageClass h) _).mpr fun j ↦ ?_
    filter_upwards [hunif j, ae_restrict_mem (measurableSet_ageClass h j)] with a ha hmem
    exact ha.trans (uniformReconstruction_eq_on_ageClass p hh hmem).symm
  rw [cycleEntropy_def, ← cycleEntropy_uniformReconstruction hh hp0 hpi hp1 hSs, cycleEntropy_def]
  exact congrArg Neg.neg (integral_congr_ae (hp_ae.mono fun a ha ↦ by dsimp only; rw [ha]))

/-! ### Within-class KL defect and global Kullback–Leibler divergence identities -/

private lemma integrableOn_condClassDensity_mul_log {p : ℝ → ℝ} {h : ℝ} {j : ℕ}
    (hP : 0 < classProb p h j) (hpi : IntegrableOn p (ageClass h j) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (ageClass h j) volume) :
    IntegrableOn (fun a ↦ condClassDensity p h j a * Real.log (condClassDensity p h j a))
      (ageClass h j) volume := by
  refine IntegrableOn.congr_fun ((hpl.div_const (classProb p h j)).sub
    (hpi.const_mul (Real.log (classProb p h j) / classProb p h j))) (fun a _ ↦ ?_)
    (measurableSet_ageClass h j)
  simp only [Pi.sub_apply, condClassDensity_apply]; by_cases hpa : p a = 0; · simp [hpa]
  rw [Real.log_div hpa hP.ne']; ring
private lemma condClassDensity_mul_log_mul_eq {p : ℝ → ℝ} {h : ℝ} {j : ℕ} (hh : 0 < h) (a : ℝ) :
    condClassDensity p h j a * Real.log (h * condClassDensity p h j a) =
      Real.log h * condClassDensity p h j a +
        condClassDensity p h j a * Real.log (condClassDensity p h j a) := by
  by_cases hφ : condClassDensity p h j a = 0; · rw [hφ]; simp
  rw [Real.log_mul hh.ne' hφ]; ring
/-- On any non-empty class (`0 < P_j^(h)`), `s_j^(h) = log h - D_j^(h)`. -/
theorem withinClassKLDefect_eq {p : ℝ → ℝ} {h : ℝ} {j : ℕ} (hh : 0 < h) (hP : 0 < classProb p h j)
    (hpi : IntegrableOn p (ageClass h j) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (ageClass h j) volume) :
    withinClassEntropy 1 p h j = Real.log h - withinClassKLDefect p h j := by
  have hφ_int : IntegrableOn (condClassDensity p h j) (ageClass h j) volume :=
    condClassDensity_def p h j ▸ hpi.div_const _
  rw [withinClassKLDefect_def, setIntegral_congr_fun (measurableSet_ageClass h j)
      (fun a _ ↦ condClassDensity_mul_log_mul_eq hh a),
    integral_add (hφ_int.const_mul _) (integrableOn_condClassDensity_mul_log hP hpi hpl),
    integral_const_mul, integral_condClassDensity_eq_one hP.ne', mul_one, withinClassEntropy_def]
  simp only [one_mul]; ring
private lemma withinClassKLDefect_eq_integral_klFun {p : ℝ → ℝ} {h : ℝ} {j : ℕ} (hh : 0 < h)
    (hP : 0 < classProb p h j) (hpi : IntegrableOn p (ageClass h j) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (ageClass h j) volume) :
    withinClassKLDefect p h j =
      ∫ a in ageClass h j, (1 / h) * InformationTheory.klFun (h * condClassDensity p h j a) ∧
    IntegrableOn (fun a ↦ (1 / h) * InformationTheory.klFun (h * condClassDensity p h j a))
      (ageClass h j) volume := by
  have hφ_int : IntegrableOn (condClassDensity p h j) (ageClass h j) volume :=
    condClassDensity_def p h j ▸ hpi.div_const _
  have hD_int := IntegrableOn.congr_fun ((hφ_int.const_mul (Real.log h)).add
    (integrableOn_condClassDensity_mul_log hP hpi hpl))
    (fun a _ ↦ (condClassDensity_mul_log_mul_eq hh a).symm) (measurableSet_ageClass h j)
  have hc_int : IntegrableOn (fun _ : ℝ ↦ (1 / h : ℝ)) (ageClass h j) volume :=
    integrableOn_const (hs := volume_ageClass_ne_top h j)
  have hsub_int : IntegrableOn (fun a ↦ 1 / h - condClassDensity p h j a) (ageClass h j) volume :=
    hc_int.sub hφ_int
  have hpt : ∀ a : ℝ, (1 / h) * InformationTheory.klFun (h * condClassDensity p h j a) =
      condClassDensity p h j a * Real.log (h * condClassDensity p h j a) +
        (1 / h - condClassDensity p h j a) := fun a ↦ by
    rw [InformationTheory.klFun_apply]; field_simp [hh.ne']; ring
  refine ⟨?_, IntegrableOn.congr_fun (hD_int.add hsub_int) (fun a _ ↦ (hpt a).symm)
    (measurableSet_ageClass h j)⟩
  rw [show (fun a ↦ (1 / h) * InformationTheory.klFun (h * condClassDensity p h j a)) = _
      from funext hpt, integral_add hD_int hsub_int, integral_sub hc_int hφ_int,
    setIntegral_const, volume_ageClass hh.le j, smul_eq_mul, mul_one_div_cancel hh.ne',
    integral_condClassDensity_eq_one hP.ne', sub_self, add_zero, withinClassKLDefect_def]
/-- `withinClassKLDefect p h j` is nonnegative on every non-empty class. -/
theorem withinClassKLDefect_nonneg {p : ℝ → ℝ} {h : ℝ} {j : ℕ} (hh : 0 < h)
    (hP : 0 < classProb p h j) (hp0 : ∀ a ∈ ageClass h j, 0 ≤ p a)
    (hpi : IntegrableOn p (ageClass h j) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (ageClass h j) volume) :
    0 ≤ withinClassKLDefect p h j := by
  rw [(withinClassKLDefect_eq_integral_klFun hh hP hpi hpl).1]
  refine setIntegral_nonneg (measurableSet_ageClass h j) fun a ha ↦ mul_nonneg
    (one_div_nonneg.mpr hh.le) (InformationTheory.klFun_nonneg ?_)
  rw [condClassDensity_apply]; exact mul_nonneg hh.le (div_nonneg (hp0 a ha) hP.le)
/-- On a non-empty class `ageClass h j`, `D_j^(h) = 0` iff `φ_j^(h) =ᵐ 1 / h`. -/
theorem withinClassKLDefect_eq_zero_iff {p : ℝ → ℝ} {h : ℝ} {j : ℕ} (hh : 0 < h)
    (hP : 0 < classProb p h j) (hp0 : ∀ a ∈ ageClass h j, 0 ≤ p a)
    (hpi : IntegrableOn p (ageClass h j) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (ageClass h j) volume) :
    withinClassKLDefect p h j = 0 ↔
      condClassDensity p h j =ᵐ[volume.restrict (ageClass h j)] fun _ ↦ 1 / h := by
  obtain ⟨heq, hkl_int⟩ := withinClassKLDefect_eq_integral_klFun hh hP hpi hpl
  have hφ0 : ∀ a ∈ ageClass h j, 0 ≤ h * condClassDensity p h j a := fun a ha ↦ by
    rw [condClassDensity_apply]; exact mul_nonneg hh.le (div_nonneg (hp0 a ha) hP.le)
  have hkl0 : 0 ≤ᵐ[volume.restrict (ageClass h j)]
      fun a ↦ (1 / h) * InformationTheory.klFun (h * condClassDensity p h j a) :=
    (ae_restrict_mem (measurableSet_ageClass h j)).mono fun a ha ↦
      mul_nonneg (one_div_nonneg.mpr hh.le) (InformationTheory.klFun_nonneg (hφ0 a ha))
  rw [heq, setIntegral_eq_zero_iff_of_nonneg_ae hkl0 hkl_int]
  refine ⟨fun hae ↦ ?_, fun hae ↦ hae.mono fun a ha ↦ ?_⟩
  · filter_upwards [hae, ae_restrict_mem (measurableSet_ageClass h j)] with a ha hmem
    exact eq_one_div_of_mul_eq_one_right ((InformationTheory.klFun_eq_zero_iff
      (hφ0 a hmem)).mp ((mul_eq_zero.mp ha).resolve_left (one_div_ne_zero hh.ne')))
  · change (1 / h) * InformationTheory.klFun (h * condClassDensity p h j a) = 0
    rw [ha, mul_one_div_cancel hh.ne', InformationTheory.klFun_one, mul_zero]
private lemma classProb_mul_withinClassKLDefect_nonneg {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume) (j : ℕ) :
    0 ≤ classProb p h j * withinClassKLDefect p h j := by
  by_cases hP : classProb p h j = 0; · simp [hP]
  have hP_pos := lt_of_le_of_ne (classProb_nonneg hp0 h j) (Ne.symm hP)
  have hsub := ageClass_subset_Ici hh.le j
  exact mul_nonneg hP_pos.le (withinClassKLDefect_nonneg hh hP_pos
    (fun a ha ↦ hp0 a (hsub ha)) (hpi.mono_set hsub) (hpl.mono_set hsub))
private lemma hasSum_classProb_mul_withinClassKLDefect {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    HasSum (fun j ↦ classProb p h j * withinClassKLDefect p h j)
      ((∫ a in Ici (0 : ℝ), p a) * Real.log h - (cycleEntropy 1 p - classShannonEntropy p h)) := by
  have hpl1 : IntegrableOn (fun a ↦ p a * Real.log (1 * p a)) (Ici 0) volume := by
    simpa only [one_mul] using hpl
  have h2 : HasSum (fun j ↦ classProb p h j * withinClassEntropy 1 p h j)
      (cycleEntropy 1 p - classShannonEntropy p h) := by
    have hs := summable_classProb_mul_withinClassEntropy hh zero_lt_one hp0 hpi hpl1 hSs
    have heq := general_exact_entropy_reconstruction hh zero_lt_one hp0 hpi hpl1 hSs
    convert hs.hasSum using 1; linarith
  refine (((hasSum_classProb hh hpi).mul_right (Real.log h)).sub h2).congr_fun fun j ↦ ?_
  by_cases hP : classProb p h j = 0; · simp [hP]
  have hP_pos := lt_of_le_of_ne (classProb_nonneg hp0 h j) (Ne.symm hP)
  have hsub := ageClass_subset_Ici hh.le j
  rw [withinClassKLDefect_eq hh hP_pos (hpi.mono_set hsub) (hpl.mono_set hsub)]; ring
/-- Exact within-class defect decomposition: `S_h + log h = S + ∑' j, P_j^(h) * D_j^(h)`. -/
theorem corrected_entropy_exact_defect {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    classShannonEntropy p h + Real.log h =
      cycleEntropy 1 p + ∑' j : ℕ, classProb p h j * withinClassKLDefect p h j := by
  have hs := (hasSum_classProb_mul_withinClassKLDefect hh hp0 hpi hpl hSs).tsum_eq
  linarith [show (∫ a in Ici (0 : ℝ), p a) * Real.log h = Real.log h by rw [hp1, one_mul]]
private lemma ae_zero_or_uniformReconstruction_pos {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume) :
    ∀ᵐ a ∂volume.restrict (Ici (0 : ℝ)),
      (p a = 0 ∧ uniformReconstruction p h a = 0) ∨ 0 < uniformReconstruction p h a := by
  rw [← iUnion_ageClass hh]; refine (ae_restrict_iUnion_iff (ageClass h) _).mpr fun j ↦ ?_
  have hsub := ageClass_subset_Ici hh.le j; by_cases hP : classProb p h j = 0
  · have hz : p =ᵐ[volume.restrict (ageClass h j)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem (measurableSet_ageClass h j)
        fun a ha ↦ hp0 a (hsub ha)) (hpi.mono_set hsub)).mp (classProb_def p h j ▸ hP)
    filter_upwards [hz, ae_restrict_mem (measurableSet_ageClass h j)] with a hpa ha
    exact Or.inl ⟨hpa, by rw [uniformReconstruction_eq_on_ageClass p hh ha, hP, zero_div]⟩
  · filter_upwards [ae_restrict_mem (measurableSet_ageClass h j)] with a ha
    exact Or.inr (uniformReconstruction_eq_on_ageClass p hh ha ▸
      div_pos (lt_of_le_of_ne (classProb_nonneg hp0 h j) (Ne.symm hP)) hh)
private lemma integral_uniformReconstruction_mul_klFun {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    IntegrableOn (fun a ↦ uniformReconstruction p h a *
        InformationTheory.klFun (p a / uniformReconstruction p h a)) (Ici 0) volume ∧
      (∫ a in Ici (0 : ℝ), uniformReconstruction p h a *
        InformationTheory.klFun (p a / uniformReconstruction p h a)) =
        ∑' j : ℕ, classProb p h j * withinClassKLDefect p h j := by
  let g := fun a ↦ uniformReconstruction p h a *
    InformationTheory.klFun (p a / uniformReconstruction p h a)
  refine integrableOn_and_integral_eq_tsum_of_nonneg hh (fun a ha ↦ ?_)
    (hasSum_classProb_mul_withinClassKLDefect hh hp0 hpi hpl hSs).summable fun j ↦ ?_
  · have hu0 := uniformReconstruction_nonneg hh hp0 a
    exact mul_nonneg hu0 (InformationTheory.klFun_nonneg (div_nonneg (hp0 a ha) hu0))
  · have hsub := ageClass_subset_Ici hh.le j; by_cases hP : classProb p h j = 0
    · have heq : ∀ a ∈ ageClass h j, g a = 0 := fun a ha ↦ by
        dsimp only [g]; rw [uniformReconstruction_eq_on_ageClass p hh ha, hP, zero_div, zero_mul]
      exact ⟨integrableOn_zero.congr_fun (fun a ha ↦ (heq a ha).symm) (measurableSet_ageClass h j),
        by rw [setIntegral_eq_zero_of_forall_eq_zero heq, hP, zero_mul]⟩
    · have hP_pos := lt_of_le_of_ne (classProb_nonneg hp0 h j) (Ne.symm hP)
      obtain ⟨hD_eq, hkl_int⟩ :=
        withinClassKLDefect_eq_integral_klFun hh hP_pos (hpi.mono_set hsub) (hpl.mono_set hsub)
      have hcongr : ∀ a ∈ ageClass h j, g a =
          classProb p h j * ((1 / h) * InformationTheory.klFun (h * condClassDensity p h j a)) :=
        fun a ha ↦ by
          dsimp only [g]; rw [uniformReconstruction_eq_on_ageClass p hh ha, condClassDensity_apply,
            div_div_eq_mul_div, mul_comm (p a) h, mul_div_assoc,
            div_eq_mul_one_div (classProb p h j) h, mul_assoc]
      refine ⟨IntegrableOn.congr_fun (hkl_int.const_mul (classProb p h j))
        (fun a ha ↦ (hcongr a ha).symm) (measurableSet_ageClass h j), ?_⟩
      rw [setIntegral_congr_fun (measurableSet_ageClass h j) hcongr, integral_const_mul, hD_eq]
/-- Global KL divergence integral `D_KL(p ‖ p_h^unif)` equals `∑' j, P_j^(h) * D_j^(h)`. -/
theorem ageDensityKLDiv_uniformReconstruction_eq_tsum {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    ageDensityKLDiv p (uniformReconstruction p h) =
      ∑' j : ℕ, classProb p h j * withinClassKLDefect p h j := by
  obtain ⟨hkl_int, hkl_eq⟩ := integral_uniformReconstruction_mul_klFun hh hp0 hpi hpl hSs
  have hu_int := (integrableOn_uniformReconstruction hh hp0 hpi).1
  have hsub_int : IntegrableOn (fun a ↦ uniformReconstruction p h a *
      InformationTheory.klFun (p a / uniformReconstruction p h a) -
      uniformReconstruction p h a) (Ici 0) volume := hkl_int.sub hu_int
  have hae : (fun a ↦ p a * Real.log (p a / uniformReconstruction p h a))
      =ᵐ[volume.restrict (Ici (0 : ℝ))] fun a ↦ uniformReconstruction p h a *
        InformationTheory.klFun (p a / uniformReconstruction p h a) -
        uniformReconstruction p h a + p a := by
    filter_upwards [ae_zero_or_uniformReconstruction_pos hh hp0 hpi] with a ha
    rcases ha with ⟨hz, hu0⟩ | hu_pos
    · rw [hz, hu0]; simp
    · rw [InformationTheory.klFun_apply]; field_simp [hu_pos.ne']; ring
  rw [ageDensityKLDiv_def, integral_congr_ae hae, integral_add hsub_int hpi,
    integral_sub hkl_int hu_int, hkl_eq, integral_uniformReconstruction hh hp0 hpi]; ring
/-- Global KL representation: `S_h + log h - S = D_KL(p ‖ p_h^unif)`. -/
theorem corrected_entropy_eq_ageDensityKLDiv {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    classShannonEntropy p h + Real.log h - cycleEntropy 1 p =
      ageDensityKLDiv p (uniformReconstruction p h) := by
  rw [corrected_entropy_exact_defect hh hp0 hpi hp1 hpl hSs,
    ageDensityKLDiv_uniformReconstruction_eq_tsum hh hp0 hpi hpl hSs]; ring
private lemma ageDensityMeasure_eq_withDensity_uniformReconstruction {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume) :
    ageDensityMeasure p = (ageDensityMeasure (uniformReconstruction p h)).withDensity
      (fun a ↦ ENNReal.ofReal (p a / uniformReconstruction p h a)) := by
  let μ₀ := volume.restrict (Ici (0 : ℝ))
  have hu_m : AEMeasurable (fun a ↦ ENNReal.ofReal (uniformReconstruction p h a)) μ₀ :=
    (measurable_uniformReconstruction p h).ennreal_ofReal.aemeasurable
  have hr_m : AEMeasurable (fun a ↦ ENNReal.ofReal (p a / uniformReconstruction p h a)) μ₀ :=
    (hpi.aemeasurable.div (measurable_uniformReconstruction p h).aemeasurable).ennreal_ofReal
  have hprod_ae : (fun a ↦ ENNReal.ofReal (p a)) =ᵐ[μ₀]
      ((fun a ↦ ENNReal.ofReal (uniformReconstruction p h a)) *
        fun a ↦ ENNReal.ofReal (p a / uniformReconstruction p h a)) := by
    filter_upwards [ae_zero_or_uniformReconstruction_pos hh hp0 hpi] with a ha
    change ENNReal.ofReal (p a) = ENNReal.ofReal (uniformReconstruction p h a) *
      ENNReal.ofReal (p a / uniformReconstruction p h a)
    rcases ha with ⟨hz, hu0⟩ | hu_pos
    · rw [hz, hu0]; simp
    · rw [← ENNReal.ofReal_mul hu_pos.le, mul_div_cancel₀ _ hu_pos.ne']
  ext s hs; rw [ageDensityMeasure_def, ageDensityMeasure_def, withDensity_apply _ hs,
    withDensity_apply _ hs, setLIntegral_withDensity_eq_lintegral_mul₀ hu_m hr_m hs]
  exact lintegral_congr_ae (ae_restrict_of_ae hprod_ae)
/-- `ageDensityMeasure p` is absolutely continuous wrt `ageDensityMeasure (p_h^unif)`. -/
theorem absolutelyContinuous_ageDensityMeasure_uniformReconstruction {p : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume) :
    ageDensityMeasure p ≪ ageDensityMeasure (uniformReconstruction p h) :=
  ageDensityMeasure_eq_withDensity_uniformReconstruction hh hp0 hpi ▸
    withDensity_absolutelyContinuous _ _
/-- Canonical bridge between `InformationTheory.klDiv` on measures and `ageDensityKLDiv`. -/
theorem klDiv_ageDensityMeasure_uniformReconstruction {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    InformationTheory.klDiv (ageDensityMeasure p) (ageDensityMeasure (uniformReconstruction p h)) =
      ENNReal.ofReal (ageDensityKLDiv p (uniformReconstruction p h)) := by
  let μ₀ := volume.restrict (Ici (0 : ℝ)); let u := uniformReconstruction p h
  have : IsFiniteMeasure (ageDensityMeasure p) :=
    ageDensityMeasure_def p ▸ isFiniteMeasure_withDensity_ofReal hpi.2
  have : IsFiniteMeasure (ageDensityMeasure u) := ageDensityMeasure_def u ▸
    isFiniteMeasure_withDensity_ofReal (integrableOn_uniformReconstruction hh hp0 hpi).1.2
  have hratio : AEMeasurable (fun a ↦ p a / u a) μ₀ :=
    hpi.aemeasurable.div (measurable_uniformReconstruction p h).aemeasurable
  have hu_m : AEMeasurable (fun a ↦ ENNReal.ofReal (u a)) μ₀ :=
    (measurable_uniformReconstruction p h).ennreal_ofReal.aemeasurable
  have hg_m : AEMeasurable (fun a ↦ ENNReal.ofReal (InformationTheory.klFun (p a / u a))) μ₀ :=
    (InformationTheory.measurable_klFun.comp_aemeasurable hratio).ennreal_ofReal
  have hν_ac : ageDensityMeasure u ≪ μ₀ := ageDensityMeasure_def u ▸
    withDensity_absolutelyContinuous _ _
  have hrn : (ageDensityMeasure p).rnDeriv (ageDensityMeasure u) =ᵐ[ageDensityMeasure u]
      fun a ↦ ENNReal.ofReal (p a / u a) :=
    ageDensityMeasure_eq_withDensity_uniformReconstruction hh hp0 hpi ▸
      Measure.rnDeriv_withDensity₀ _ (hratio.ennreal_ofReal.mono_ac hν_ac)
  have htoReal : (fun a ↦ ENNReal.ofReal (InformationTheory.klFun
        ((ageDensityMeasure p).rnDeriv (ageDensityMeasure u) a).toReal)) =ᵐ[ageDensityMeasure u]
      fun a ↦ ENNReal.ofReal (InformationTheory.klFun (p a / u a)) := by
    filter_upwards [hrn, hν_ac ((ae_restrict_mem measurableSet_Ici).mono fun a ha ↦
      div_nonneg (hp0 a ha) (uniformReconstruction_nonneg hh hp0 a))] with a ha hdiv0
    rw [ha, ENNReal.toReal_ofReal hdiv0]
  obtain ⟨hkl_int, hkl_eq⟩ := integral_uniformReconstruction_mul_klFun hh hp0 hpi hpl hSs
  have hkl0 : 0 ≤ᵐ[μ₀] fun a ↦ u a * InformationTheory.klFun (p a / u a) :=
    (ae_restrict_mem measurableSet_Ici).mono fun a ha ↦ mul_nonneg
      (uniformReconstruction_nonneg hh hp0 a) (InformationTheory.klFun_nonneg
        (div_nonneg (hp0 a ha) (uniformReconstruction_nonneg hh hp0 a)))
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac
      (absolutelyContinuous_ageDensityMeasure_uniformReconstruction hh hp0 hpi),
    lintegral_congr_ae htoReal, ageDensityMeasure_def u,
    lintegral_withDensity_eq_lintegral_mul₀ hu_m hg_m,
    show ((fun a ↦ ENNReal.ofReal (u a)) *
        fun a ↦ ENNReal.ofReal (InformationTheory.klFun (p a / u a))) =
      fun a ↦ ENNReal.ofReal (u a * InformationTheory.klFun (p a / u a)) from
      funext fun a ↦ (ENNReal.ofReal_mul (uniformReconstruction_nonneg hh hp0 a)).symm,
    ← ofReal_integral_eq_lintegral_ofReal hkl_int hkl0, hkl_eq,
    ageDensityKLDiv_uniformReconstruction_eq_tsum hh hp0 hpi hpl hSs]
/-- Real-valued projection of `klDiv_ageDensityMeasure_uniformReconstruction`. -/
theorem toReal_klDiv_ageDensityMeasure_uniformReconstruction {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    (InformationTheory.klDiv (ageDensityMeasure p)
        (ageDensityMeasure (uniformReconstruction p h))).toReal =
      ageDensityKLDiv p (uniformReconstruction p h) := by
  have h0 : 0 ≤ ageDensityKLDiv p (uniformReconstruction p h) :=
    ageDensityKLDiv_uniformReconstruction_eq_tsum hh hp0 hpi hpl hSs ▸
      tsum_nonneg (classProb_mul_withinClassKLDefect_nonneg hh hp0 hpi hpl)
  rw [klDiv_ageDensityMeasure_uniformReconstruction hh hp0 hpi hpl hSs, ENNReal.toReal_ofReal h0]
/-- Under nested refinement `h_c = m * h_f`, `D_KL(p ‖ p_h^unif)` is non-increasing toward `h_f`. -/
theorem ageDensityKLDiv_uniformReconstruction_le_of_nested {p : ℝ → ℝ} {h_f : ℝ} {m : ℕ}
    (hm : 0 < m) (hh : 0 < h_f) (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hpi : IntegrableOn p (Ici 0) volume) (hp1 : ∫ a in Ici (0 : ℝ), p a = 1)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p ((m : ℝ) * h_f) j)) :
    ageDensityKLDiv p (uniformReconstruction p h_f) ≤
      ageDensityKLDiv p (uniformReconstruction p ((m : ℝ) * h_f)) := by
  have hS_fine := (summable_negMulLog_fine_iff_coarse hm hh hp0 hpi).mpr hSs
  have hc_pos : 0 < (m : ℝ) * h_f := mul_pos (Nat.cast_pos.mpr hm) hh
  linarith [classShannonEntropy_fine_add_log_le_coarse_add_log hm hh hp0 hpi hp1 hSs,
    corrected_entropy_eq_ageDensityKLDiv hh hp0 hpi hp1 hpl hS_fine,
    corrected_entropy_eq_ageDensityKLDiv hc_pos hp0 hpi hp1 hpl hSs]
/-- Corrected discrete class entropy upper-bounds continuous cycle entropy: `S ≤ S_h + log h`. -/
theorem cycleEntropy_le_classShannonEntropy_add_log {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    cycleEntropy 1 p ≤ classShannonEntropy p h + Real.log h := by
  have h0 : 0 ≤ ∑' j : ℕ, classProb p h j * withinClassKLDefect p h j :=
    tsum_nonneg (classProb_mul_withinClassKLDefect_nonneg hh hp0 hpi hpl)
  linarith [corrected_entropy_exact_defect hh hp0 hpi hp1 hpl hSs]
/-- Equality `S = S_h + log h` holds iff `p =ᵐ P_j^(h) / h` on every class `ageClass h j`. -/
theorem cycleEntropy_eq_classShannonEntropy_add_log_iff {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1)
    (hpl : IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    cycleEntropy 1 p = classShannonEntropy p h + Real.log h ↔
      ∀ j : ℕ, p =ᵐ[volume.restrict (ageClass h j)] fun _ ↦ classProb p h j / h := by
  have hsum := (hasSum_classProb_mul_withinClassKLDefect hh hp0 hpi hpl hSs).summable
  have hterm0 := classProb_mul_withinClassKLDefect_nonneg hh hp0 hpi hpl
  have hdef := corrected_entropy_exact_defect hh hp0 hpi hp1 hpl hSs
  refine ⟨fun heq j ↦ ?_, cycleEntropy_of_ae_eq_uniform hh hp0 hpi hp1 hSs⟩
  have htsum0 : ∑' k : ℕ, classProb p h k * withinClassKLDefect p h k = 0 := by linarith
  have hj0 := le_antisymm (htsum0 ▸ hsum.le_tsum j fun k _ ↦ hterm0 k) (hterm0 j)
  have hsub := ageClass_subset_Ici hh.le j; by_cases hP : classProb p h j = 0
  · have hz : p =ᵐ[volume.restrict (ageClass h j)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem (measurableSet_ageClass h j)
        fun a ha ↦ hp0 a (hsub ha)) (hpi.mono_set hsub)).mp (classProb_def p h j ▸ hP)
    filter_upwards [hz] with a ha; simp [ha, hP]
  · have hP_pos := lt_of_le_of_ne (classProb_nonneg hp0 h j) (Ne.symm hP)
    have hD0 : withinClassKLDefect p h j = 0 := (mul_eq_zero.mp hj0).resolve_left hP
    filter_upwards [(withinClassKLDefect_eq_zero_iff hh hP_pos (fun a ha ↦ hp0 a (hsub ha))
      (hpi.mono_set hsub) (hpl.mono_set hsub)).mp hD0] with a ha
    rw [← mul_condClassDensity_eq hP a, ha, mul_one_div]

/-! ### Continuous limit of corrected discrete entropy, generation time, and potential -/

/-- `p` has compact support on the subspace `[0, ∞)` iff `p` vanishes above some `L ≥ 0`. -/
theorem hasCompactSupport_domRestrict_Ici_iff {p : ℝ → ℝ} :
    HasCompactSupport ((Ici (0 : ℝ)).domRestrict p) ↔ ∃ L ≥ 0, ∀ a > L, p a = 0 := by
  refine ⟨fun hK ↦ ?_, fun ⟨L, _, hL⟩ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := (hK.image continuous_subtype_val).bddAbove
    refine ⟨max B 0, le_max_right B 0, fun a ha ↦ ?_⟩
    have ha0 : 0 ≤ a := (le_max_right B 0).trans ha.le; by_contra hpa
    have hmem : (⟨a, ha0⟩ : Ici (0 : ℝ)) ∈ tsupport ((Ici (0 : ℝ)).domRestrict p) :=
      subset_tsupport _ (Function.mem_support.mpr
        (show ((Ici (0 : ℝ)).domRestrict p) ⟨a, ha0⟩ ≠ 0 from hpa))
    linarith [hB ⟨⟨a, ha0⟩, hmem, rfl⟩, le_max_left B 0]
  · let f : Icc (0 : ℝ) L → Ici (0 : ℝ) := fun x ↦ ⟨x.1, x.2.1⟩
    have hrc := isCompact_range (f := f) (continuous_subtype_val.subtype_mk fun x ↦ x.2.1)
    have hsub : Function.support ((Ici (0 : ℝ)).domRestrict p) ⊆ Set.range f := fun y hy ↦
      ⟨⟨y.1, y.2, not_lt.mp fun hgt ↦ hy (hL y.1 hgt)⟩, Subtype.ext rfl⟩
    exact IsCompact.of_isClosed_subset hrc (isClosed_tsupport _) (closure_minimal hsub hrc.isClosed)
private lemma integrableOn_of_continuousOn_hasCompactSupport {p : ℝ → ℝ}
    (hpc : ContinuousOn p (Ici 0)) (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict p)) :
    IntegrableOn p (Ici 0) volume ∧ IntegrableOn (fun a ↦ a * p a) (Ici 0) volume ∧
      IntegrableOn (fun a ↦ p a * Real.log (p a)) (Ici 0) volume := by
  obtain ⟨L, _, hL⟩ := hasCompactSupport_domRestrict_Ici_iff.mp hps
  have haux : ∀ {F : ℝ → ℝ}, ContinuousOn F (Ici 0) → (∀ a > L, F a = 0) →
      IntegrableOn F (Ici 0) volume := fun {F} hFc hFz ↦ by
    have hind : Integrable ((Icc 0 L).indicator F) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        ((hFc.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc)
    refine hind.integrableOn.congr_fun (fun a (ha : 0 ≤ a) ↦ ?_) measurableSet_Ici
    by_cases haL : a ≤ L
    · exact indicator_of_mem (mem_Icc.mpr ⟨ha, haL⟩) _
    · rw [indicator_of_notMem (fun h ↦ haL (mem_Icc.mp h).2), hFz a (not_le.mp haL)]
  have hlog_cont : ContinuousOn (fun a ↦ p a * Real.log (p a)) (Ici 0) :=
    (Real.continuous_negMulLog.neg.comp_continuousOn hpc).congr fun _ _ ↦ by simp [Real.negMulLog]
  exact ⟨haux hpc hL, haux (continuousOn_id.mul hpc) (fun a ha ↦ by simp [hL a ha]),
    haux hlog_cont (fun a ha ↦ by simp [hL a ha])⟩
private lemma summable_negMulLog_classProb_of_hasCompactSupport {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict p)) :
    Summable (fun j ↦ Real.negMulLog (classProb p h j)) := by
  obtain ⟨L, _, hL⟩ := hasCompactSupport_domRestrict_Ici_iff.mp hps
  refine summable_of_ne_finset_zero (s := Finset.range (Nat.floor (L / h) + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  have hlt := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (L / h))
  have hle : ((Nat.floor (L / h) : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjL : L < (j : ℝ) * h := hlt.trans_le (mul_le_mul_of_nonneg_right hle hh.le)
  simp [show classProb p h j = 0 from classProb_def p h j ▸ setIntegral_eq_zero_of_forall_eq_zero
    fun a ha ↦ hL a (hjL.trans_le (mem_ageClass_iff.mp ha).1)]
private lemma uniformContinuousOn_of_continuousOn_hasCompactSupport {p : ℝ → ℝ}
    (hpc : ContinuousOn p (Ici 0)) (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict p)) :
    UniformContinuousOn p (Ici 0) := by
  obtain ⟨L, _, hL⟩ := hasCompactSupport_domRestrict_Ici_iff.mp hps
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 (L + 1))
    (hpc.mono Icc_subset_Ici_self)
  rw [Metric.uniformContinuousOn_iff] at huc ⊢; intro ε hε; obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := huc ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
  have hxy_abs : |x - y| < 1 := by simpa only [Real.dist_eq] using hxy.trans_le (min_le_right δ₀ 1)
  by_cases hxL : L < x ∧ L < y
  · simp [hL x hxL.1, hL y hxL.2, hε]
  · have hb : x ≤ L + 1 ∧ y ≤ L + 1 := by
      rcases not_and_or.mp hxL with h1 | h2 <;> constructor <;>
        linarith [not_lt.mp ‹_›, (abs_lt.mp hxy_abs).1, (abs_lt.mp hxy_abs).2]
    exact hδ₀_spec x ⟨hx, hb.1⟩ y ⟨hy, hb.2⟩ (hxy.trans_le (min_le_left δ₀ 1))
/-- Every continuous, compactly supported probability density on `[0, ∞)` has `T > 0`. -/
theorem generationTime_pos_of_continuousOn {p : ℝ → ℝ} (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hpc : ContinuousOn p (Ici 0)) (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict p))
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1) : 0 < generationTime p :=
  generationTime_pos hp0 (hp1 ▸ one_ne_zero)
    (integrableOn_of_continuousOn_hasCompactSupport hpc hps).2.1
/-- `uniformReconstruction p h` converges uniformly to `p` on `[0, ∞)` as `h → 0⁺`. -/
theorem tendstoUniformlyOn_uniformReconstruction {p : ℝ → ℝ} (hpc : ContinuousOn p (Ici 0))
    (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict p)) :
    TendstoUniformlyOn (fun h a ↦ uniformReconstruction p h a) p (𝓝[>] 0) (Ici 0) := by
  have hpi := (integrableOn_of_continuousOn_hasCompactSupport hpc hps).1
  have huc := uniformContinuousOn_of_continuousOn_hasCompactSupport hpc hps
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh a ha
  let j := Nat.floor (a / h); have haj : a ∈ ageClass h j := mem_ageClass_floor hh.1 ha
  have hp_j := hpi.mono_set (ageClass_subset_Ici hh.1.le j)
  have hc_j : IntegrableOn (fun _ : ℝ ↦ p a) (ageClass h j) volume :=
    integrableOn_const (hs := volume_ageClass_ne_top h j)
  have hu_eq : uniformReconstruction p h a - p a = (1 / h) * ∫ s in ageClass h j, (p s - p a) := by
    rw [uniformReconstruction_eq_on_ageClass p hh.1 haj, integral_sub hp_j hc_j, ← classProb_def,
      setIntegral_const, volume_ageClass hh.1.le j, smul_eq_mul]; field_simp [hh.1.ne']
  have hle : |uniformReconstruction p h a - p a| ≤ ε / 2 := by
    rw [hu_eq, abs_mul, abs_of_pos (one_div_pos.mpr hh.1), ← Real.norm_eq_abs,
      ← show (1 / h) * ∫ _ in ageClass h j, (ε / 2) = ε / 2 by
        rw [setIntegral_const, volume_ageClass hh.1.le j, smul_eq_mul]; field_simp [hh.1.ne']]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (hp_j.sub hc_j).norm
        (integrableOn_const (C := ε / 2) (hs := volume_ageClass_ne_top h j))
        (measurableSet_ageClass h j) fun s hs ↦ ?_)) (one_div_nonneg.mpr hh.1.le)
    have hdist : dist s a < δ := by
      rw [Real.dist_eq, abs_lt]; rw [mem_ageClass_iff] at haj hs
      exact ⟨by linarith [hh.2], by linarith [hh.2]⟩
    exact (hδ_spec s (ageClass_subset_Ici hh.1.le j hs) a ha hdist).le
  rw [Real.dist_eq, abs_sub_comm]; exact hle.trans_lt (half_lt_self hε)
/-- Uniform histogram convergence in supremum norm: `sup_{a ≥ 0} |p_h^unif(a) - p(a)| → 0`. -/
theorem tendsto_sSup_abs_uniformReconstruction_sub {p : ℝ → ℝ} (hpc : ContinuousOn p (Ici 0))
    (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict p)) :
    Tendsto (fun h ↦ sSup ((fun a ↦ |uniformReconstruction p h a - p a|) '' Ici 0))
      (𝓝[>] 0) (𝓝 0) := by
  have hunif := tendstoUniformlyOn_uniformReconstruction hpc hps
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)] with h hh
  have hub : ∀ y ∈ (fun a ↦ |uniformReconstruction p h a - p a|) '' Ici (0 : ℝ), y ≤ ε / 2 := by
    rintro _ ⟨a, ha, rfl⟩; have hd := hh a ha; rw [Real.dist_eq, abs_sub_comm] at hd; exact hd.le
  have h0_le : 0 ≤ sSup ((fun a ↦ |uniformReconstruction p h a - p a|) '' Ici (0 : ℝ)) :=
    (abs_nonneg _).trans (le_csSup ⟨ε / 2, hub⟩ ⟨0, le_rfl, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0_le]
  exact (csSup_le (nonempty_Ici.image _) hub).trans_lt (half_lt_self hε)
/-- Continuous limit of the corrected discrete class entropy: `S_h + log h → S` as `h → 0⁺`. -/
theorem tendsto_corrected_entropy_continuous_limit {p : ℝ → ℝ} (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hpc : ContinuousOn p (Ici 0)) (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict p))
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1) :
    Tendsto (fun h ↦ classShannonEntropy p h + Real.log h) (𝓝[>] 0) (𝓝 (cycleEntropy 1 p)) := by
  obtain ⟨hpi, _, hpl⟩ := integrableOn_of_continuousOn_hasCompactSupport hpc hps
  obtain ⟨L, hL0, hL⟩ := hasCompactSupport_domRestrict_Ici_iff.mp hps
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hL0⟩
    (hpc.mono Icc_subset_Ici_self)
  let M := p x₀; have hM0 : 0 ≤ M := hp0 x₀ hx₀.1
  have hM : ∀ a ∈ Ici (0 : ℝ), p a ≤ M := fun a ha ↦
    if haL : a ≤ L then hmax ⟨ha, haL⟩ else hL a (not_le.mp haL) ▸ hM0
  let ψ : ℝ → ℝ := fun x ↦ x * Real.log x
  have hψ_cont : Continuous ψ := Real.continuous_negMulLog.neg.congr fun x ↦ by
    simp [ψ, Real.negMulLog]
  have hψ_uc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 M) hψ_cont.continuousOn
  have hunif := tendstoUniformlyOn_uniformReconstruction hpc hps
  have hcut : ∀ {F : ℝ → ℝ}, IntegrableOn F (Ici 0) volume → (∀ a > L + 1, F a = 0) →
      ∫ a in Ici (0 : ℝ), F a = ∫ a in Icc 0 (L + 1), F a := fun hFi hFz ↦ by
    have hunion : Icc (0 : ℝ) (L + 1) ∪ Ioi (L + 1) = Ici 0 := Icc_union_Ioi_eq_Ici (by linarith)
    have hdisj : Disjoint (Icc (0 : ℝ) (L + 1)) (Ioi (L + 1)) :=
      disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
      (hFi.mono_set (hunion ▸ subset_union_left)) (hFi.mono_set (hunion ▸ subset_union_right)),
      setIntegral_eq_zero_of_forall_eq_zero (fun a (ha : a ∈ Ioi (L + 1)) ↦ hFz a ha), add_zero]
  have hint_tendsto : Tendsto (fun h ↦ ∫ a in Ici (0 : ℝ), ψ (uniformReconstruction p h a))
      (𝓝[>] 0) (𝓝 (∫ a in Ici (0 : ℝ), ψ (p a))) := by
    rw [Metric.tendsto_nhds]; intro ε hε; have hL2 : 0 < L + 2 := by linarith
    obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp hψ_uc (ε / (L + 2))
      (div_pos hε hL2)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, Metric.tendstoUniformlyOn_iff.mp hunif η hη]
      with h ⟨hh0, hh1⟩ hdist
    have hu_log_int : IntegrableOn (fun a ↦ ψ (uniformReconstruction p h a)) (Ici 0) volume :=
      (hasSum_mul_log_uniformReconstruction hh0 hp0 hpi
        (summable_negMulLog_classProb_of_hasCompactSupport hh0 hps)).1
    have hu_eq_Icc := hcut hu_log_int fun a ha ↦ by
      have haj := mem_ageClass_floor hh0 (by linarith : 0 ≤ a)
      have hjL : L < (Nat.floor (a / h) : ℝ) * h := by rw [mem_ageClass_iff] at haj; linarith
      have hP0 : classProb p h (Nat.floor (a / h)) = 0 := classProb_def p h _ ▸
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
          hL s (hjL.trans_le (mem_ageClass_iff.mp hs).1)
      dsimp only [ψ]; rw [uniformReconstruction_eq_on_ageClass p hh0 haj, hP0, zero_div, zero_mul]
    have hp_Icc : IntegrableOn (fun a ↦ ψ (p a)) (Icc 0 (L + 1)) volume :=
      hpl.mono_set Icc_subset_Ici_self
    have hu_Icc : IntegrableOn (fun a ↦ ψ (uniformReconstruction p h a)) (Icc 0 (L + 1)) volume :=
      hu_log_int.mono_set Icc_subset_Ici_self
    rw [Real.dist_eq, hu_eq_Icc, hcut hpl (fun a ha ↦ by rw [hL a (by linarith), zero_mul]),
      ← integral_sub hu_Icc hp_Icc, ← Real.norm_eq_abs]
    refine ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hu_Icc.sub hp_Icc).norm
      (integrableOn_const (C := ε / (L + 2)) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      fun a ha ↦ ?_)).trans_lt
      (by rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), sub_zero, smul_eq_mul,
            mul_div_assoc', div_lt_iff₀ hL2]; nlinarith)
    have hu_le : uniformReconstruction p h a ≤ M := by
      rw [uniformReconstruction_eq_on_ageClass p hh0 (mem_ageClass_floor hh0 ha.1), classProb_def]
      refine (div_le_iff₀ hh0).mpr ((setIntegral_mono_on
        (hpi.mono_set (ageClass_subset_Ici hh0.le _))
        (integrableOn_const (C := M) (hs := volume_ageClass_ne_top h _))
        (measurableSet_ageClass h _) fun s hs ↦ hM s (ageClass_subset_Ici hh0.le _ hs)).trans_eq ?_)
      rw [setIntegral_const, volume_ageClass hh0.le, smul_eq_mul]; ring
    have hd := hdist a ha.1; rw [dist_comm] at hd
    exact (hη_spec _ ⟨uniformReconstruction_nonneg hh0 hp0 a, hu_le⟩ _
      ⟨hp0 a ha.1, hM a ha.1⟩ hd).le
  have hneg : Tendsto (fun h ↦ cycleEntropy 1 (uniformReconstruction p h)) (𝓝[>] 0)
      (𝓝 (cycleEntropy 1 p)) := by simpa only [cycleEntropy_def, one_mul, ψ] using hint_tendsto.neg
  refine hneg.congr' ?_; filter_upwards [self_mem_nhdsWithin] with h hh
  exact cycleEntropy_uniformReconstruction hh hp0 hpi hp1
    (summable_negMulLog_classProb_of_hasCompactSupport hh hps)
/-- Continuous fine-mesh limit of KL divergence: `D_KL(p ‖ p_h^unif) → 0` as `h → 0⁺`. -/
theorem tendsto_ageDensityKLDiv_uniformReconstruction {p : ℝ → ℝ} (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hpc : ContinuousOn p (Ici 0)) (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict p))
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1) :
    Tendsto (fun h ↦ ageDensityKLDiv p (uniformReconstruction p h)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hpi, _, hpl⟩ := integrableOn_of_continuousOn_hasCompactSupport hpc hps
  have hlim := (tendsto_corrected_entropy_continuous_limit hp0 hpc hps hp1).sub
    (tendsto_const_nhds (x := cycleEntropy 1 p))
  rw [sub_self] at hlim; refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with h hh
  exact corrected_entropy_eq_ageDensityKLDiv hh hp0 hpi hp1 hpl
    (summable_negMulLog_classProb_of_hasCompactSupport hh hps)

/-! ### Midpoint generation time, evolutionary entropy, and reproductive potential limits -/

private lemma abs_midpoint_term_sub_integral_le {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hap : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) (j : ℕ) :
    |classProb p h j * (((j : ℝ) + 1 / 2) * h) - ∫ a in ageClass h j, a * p a| ≤
      (h / 2) * classProb p h j := by
  let m := ((j : ℝ) + 1 / 2) * h; have hsub := ageClass_subset_Ici hh.le j
  have hp_j := hpi.mono_set hsub; have hap_j := hap.mono_set hsub
  have heq : classProb p h j * m - ∫ a in ageClass h j, a * p a =
      ∫ a in ageClass h j, ((m - a) * p a) := by
    rw [show (fun a ↦ (m - a) * p a) = fun a ↦ m * p a - a * p a from funext fun a ↦ sub_mul _ _ _,
      integral_sub (hp_j.const_mul _) hap_j, integral_const_mul, classProb_def, mul_comm]
  rw [heq, ← Real.norm_eq_abs, ← show ∫ a in ageClass h j, (h / 2) * p a =
    (h / 2) * classProb p h j by rw [integral_const_mul, classProb_def]]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (IntegrableOn.congr_fun ((hp_j.const_mul m).sub hap_j) (fun a _ ↦ (sub_mul _ _ _).symm)
      (measurableSet_ageClass h j)).norm (hp_j.const_mul _) (measurableSet_ageClass h j)
    fun a ha ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 a (hsub ha))]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) (hp0 a (hsub ha))
  rw [mem_ageClass_iff] at ha; dsimp only [m]; exact ⟨by linarith, by linarith⟩
private lemma summable_midpointGenerationTime {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hap : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    Summable (fun j ↦ classProb p h j * (((j : ℝ) + 1 / 2) * h)) := by
  have hiU := iUnion_ageClass hh; have hap_sum : Summable (fun j ↦ ∫ a in ageClass h j, a * p a) :=
    (hasSum_integral_iUnion (measurableSet_ageClass h) (pairwiseDisjoint_ageClass h)
      (by rwa [hiU])).summable
  exact Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (classProb_nonneg hp0 h j) (by positivity))
    (fun j ↦ by linarith [(abs_le.mp (abs_midpoint_term_sub_integral_le hh hp0 hpi hap j)).2])
    (hap_sum.add ((hasSum_classProb hh hpi).summable.mul_left (h / 2)))
/-- For `0 < h`, `generationTime (uniformReconstruction p h) = midpointGenerationTime p h`. -/
theorem generationTime_uniformReconstruction {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hap : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    generationTime (uniformReconstruction p h) = midpointGenerationTime p h := by
  rw [generationTime_def, midpointGenerationTime_def]
  refine (integrableOn_and_integral_eq_tsum_of_nonneg hh
    (fun a ha ↦ mul_nonneg ha (uniformReconstruction_nonneg hh hp0 a))
    (summable_midpointGenerationTime hh hp0 hpi hap) fun j ↦ ?_).2
  have hid_int : IntegrableOn (fun a : ℝ ↦ a) (ageClass h j) volume :=
    ageClass_def h j ▸ continuousOn_id.integrableOn_Icc.mono_set Ico_subset_Icc_self
  refine ⟨IntegrableOn.congr_fun (hid_int.mul_const (classProb p h j / h))
    (fun a ha ↦ by rw [uniformReconstruction_eq_on_ageClass p hh ha]) (measurableSet_ageClass h j),
    ?_⟩
  have hid_eq : ∫ a in ageClass h j, a = h * (((j : ℝ) + 1 / 2) * h) := by
    rw [ageClass_def, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), integral_id]; ring
  rw [setIntegral_congr_fun (measurableSet_ageClass h j) (g := fun a ↦ a * (classProb p h j / h))
    (fun a ha ↦ by dsimp only; rw [uniformReconstruction_eq_on_ageClass p hh ha]),
    integral_mul_const, hid_eq]; field_simp [hh.ne']
/-- For `0 < h` and a probability density `p` with integrable first moment, `T_h^unif > 0`. -/
theorem midpointGenerationTime_pos {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp1 : ∫ a in Ici (0 : ℝ), p a = 1)
    (hap : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) : 0 < midpointGenerationTime p h := by
  have hpi := integrableOn_of_integral_eq_one hp1
  have hlow : HasSum (fun j ↦ classProb p h j * (h / 2)) (h / 2) := by
    simpa only [hp1, one_mul] using (hasSum_classProb hh hpi).mul_right (h / 2)
  exact (half_pos hh).trans_le (hasSum_le (fun j ↦ mul_le_mul_of_nonneg_left
    (by linarith [mul_nonneg (Nat.cast_nonneg j) hh.le]) (classProb_nonneg hp0 h j)) hlow
    (midpointGenerationTime_def p h ▸ (summable_midpointGenerationTime hh hp0 hpi hap).hasSum))
/-- Midpoint generation time approximation bound: `|T_h^unif - T| ≤ h / 2`. -/
theorem abs_midpointGenerationTime_sub_le {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1) (hap : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    |midpointGenerationTime p h - generationTime p| ≤ h / 2 := by
  have hiU := iUnion_ageClass hh
  have hmid := midpointGenerationTime_def p h ▸
    (summable_midpointGenerationTime hh hp0 hpi hap).hasSum
  have hT : HasSum (fun j ↦ ∫ a in ageClass h j, a * p a) (generationTime p) := by
    rw [generationTime_def, ← hiU]
    exact hasSum_integral_iUnion (measurableSet_ageClass h) (pairwiseDisjoint_ageClass h)
      (by rwa [hiU])
  have hbnd : HasSum (fun j ↦ (h / 2) * classProb p h j) (h / 2) := by
    simpa only [hp1, mul_one] using (hasSum_classProb hh hpi).mul_left (h / 2)
  have hterm := abs_midpoint_term_sub_integral_le hh hp0 hpi hap
  exact abs_le.mpr ⟨hasSum_le (fun j ↦ (abs_le.mp (hterm j)).1) hbnd.neg (hmid.sub hT),
    hasSum_le (fun j ↦ (abs_le.mp (hterm j)).2) (hmid.sub hT) hbnd⟩
/-- As `h → 0⁺`, `midpointGenerationTime p h` converges to `generationTime p`. -/
theorem tendsto_midpointGenerationTime {p : ℝ → ℝ} (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hpi : IntegrableOn p (Ici 0) volume) (hp1 : ∫ a in Ici (0 : ℝ), p a = 1)
    (hap : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume) :
    Tendsto (midpointGenerationTime p) (𝓝[>] 0) (𝓝 (generationTime p)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun h : ℝ ↦ h / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using ((continuous_id'.div_const (2 : ℝ)).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [Real.norm_eq_abs]; exact abs_midpointGenerationTime_sub_le hh hp0 hpi hp1 hap
/-- Continuous limit of evolutionary entropy: `H_h^unif → H` as `h → 0⁺`. -/
theorem tendsto_uniformEvolutionaryEntropy {p : ℝ → ℝ} (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a)
    (hpc : ContinuousOn p (Ici 0)) (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict p))
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1) :
    Tendsto (uniformEvolutionaryEntropy p) (𝓝[>] 0) (𝓝 (evolutionaryEntropy 1 p)) := by
  obtain ⟨hpi, hap, _⟩ := integrableOn_of_continuousOn_hasCompactSupport hpc hps
  rw [evolutionaryEntropy_def]; exact ((tendsto_corrected_entropy_continuous_limit hp0 hpc hps
    hp1).div (tendsto_midpointGenerationTime hp0 hpi hp1 hap)
    (generationTime_pos_of_continuousOn hp0 hpc hps hp1).ne').congr
    fun h ↦ (uniformEvolutionaryEntropy_def p h).symm
private lemma reproductiveDensity_uniformNetReproductive (r : ℝ) (p : ℝ → ℝ) (h : ℝ) :
    reproductiveDensity (uniformNetReproductive r p h) r = uniformReconstruction p h := by
  ext a; rw [reproductiveDensity_apply, uniformNetReproductive_apply, ← mul_assoc, ← Real.exp_add,
    neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
/-- For `0 < h` and probability density `p`, `uniformNetReproductive r p h` has rate `r`. -/
theorem isEulerLotkaRate_uniformNetReproductive {r : ℝ} {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hp1 : ∫ a in Ici (0 : ℝ), p a = 1) :
    IsEulerLotkaRate (uniformNetReproductive r p h) r := by
  rw [isEulerLotkaRate_iff_integral_eq_one,
    show (fun a ↦ Real.exp (-r * a) * uniformNetReproductive r p h a) = uniformReconstruction p h
      by rw [← reproductiveDensity_def, reproductiveDensity_uniformNetReproductive],
    integral_uniformReconstruction hh hp0 (integrableOn_of_integral_eq_one hp1), hp1]
/-- The continuous potential of `uniformNetReproductive r p h` at `τ = 1` is `uniformPotential`. -/
theorem reproductivePotential_uniformNetReproductive {r : ℝ} {p : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ p a) (hpi : IntegrableOn p (Ici 0) volume)
    (hp1 : ∫ a in Ici (0 : ℝ), p a = 1) (hap : IntegrableOn (fun a ↦ a * p a) (Ici 0) volume)
    (hSs : Summable fun j ↦ Real.negMulLog (classProb p h j)) :
    reproductivePotential 1 (uniformNetReproductive r p h) (uniformReconstruction p h) =
      uniformPotential r p h := by
  have hV0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ uniformNetReproductive r p h a := fun a _ ↦
    uniformNetReproductive_apply r p h a ▸ mul_nonneg (Real.exp_nonneg _)
      (uniformReconstruction_nonneg hh hp0 a)
  have hT_pos : 0 < generationTime (reproductiveDensity (uniformNetReproductive r p h) r) := by
    rw [reproductiveDensity_uniformNetReproductive,
      generationTime_uniformReconstruction hh hp0 hpi hap]
    exact midpointGenerationTime_pos hh hp0 hp1 hap
  have hS_int : IntegrableOn (fun a ↦ reproductiveDensity (uniformNetReproductive r p h) r a *
      Real.log (1 * reproductiveDensity (uniformNetReproductive r p h) r a)) (Ici 0) volume := by
    rw [reproductiveDensity_uniformNetReproductive]
    simpa only [one_mul] using (hasSum_mul_log_uniformReconstruction hh hp0 hpi hSs).1
  have hpot := reproductivePotential_eq_sub zero_lt_one hV0 hT_pos hS_int
  rw [reproductiveDensity_uniformNetReproductive] at hpot
  rw [hpot, evolutionaryEntropy_def, cycleEntropy_uniformReconstruction hh hp0 hpi hp1 hSs,
    generationTime_uniformReconstruction hh hp0 hpi hap, ← uniformEvolutionaryEntropy_def,
    uniformPotential_def]
/-- Exact error identity for uniformly reconstructed potential: `Φ_h^unif - Φ = -(H_h^unif - H)`. -/
theorem uniformPotential_sub_eq {V : ℝ → ℝ} {r h : ℝ} (hV0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hr : IsEulerLotkaRate V r) (hpc : ContinuousOn (reproductiveDensity V r) (Ici 0))
    (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict (reproductiveDensity V r))) :
    uniformPotential r (reproductiveDensity V r) h -
        reproductivePotential 1 V (reproductiveDensity V r) =
      -(uniformEvolutionaryEntropy (reproductiveDensity V r) h -
        evolutionaryEntropy 1 (reproductiveDensity V r)) := by
  have hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ reproductiveDensity V r a := fun a ha ↦
    reproductiveDensity_apply V r a ▸ mul_nonneg (Real.exp_nonneg _) (hV0 a ha)
  have hpl : IntegrableOn (fun a ↦ reproductiveDensity V r a *
      Real.log (1 * reproductiveDensity V r a)) (Ici 0) volume := by
    simpa only [one_mul] using (integrableOn_of_continuousOn_hasCompactSupport hpc hps).2.2
  rw [uniformPotential_def, reproductivePotential_eq_sub zero_lt_one hV0
    (generationTime_pos_of_continuousOn hp0 hpc hps (integral_reproductiveDensity hr)) hpl]; ring
/-- Zero-limit form of uniformly reconstructed potential: `Φ_h^unif - Φ → 0` as `h → 0⁺`. -/
theorem tendsto_uniformPotential_sub {V : ℝ → ℝ} {r : ℝ} (hV0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hr : IsEulerLotkaRate V r) (hpc : ContinuousOn (reproductiveDensity V r) (Ici 0))
    (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict (reproductiveDensity V r))) :
    Tendsto (fun h ↦ uniformPotential r (reproductiveDensity V r) h -
        reproductivePotential 1 V (reproductiveDensity V r)) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ reproductiveDensity V r a := fun a ha ↦
    reproductiveDensity_apply V r a ▸ mul_nonneg (Real.exp_nonneg _) (hV0 a ha)
  have hlim := ((tendsto_uniformEvolutionaryEntropy hp0 hpc hps
    (integral_reproductiveDensity hr)).sub
    (tendsto_const_nhds (x := evolutionaryEntropy 1 (reproductiveDensity V r)))).neg
  rw [sub_self, neg_zero] at hlim
  exact hlim.congr fun h ↦ (uniformPotential_sub_eq hV0 hr hpc hps).symm
/-- Continuous limit of uniformly reconstructed potential: `Φ_h^unif → Φ` as `h → 0⁺`. -/
theorem tendsto_uniformPotential {V : ℝ → ℝ} {r : ℝ} (hV0 : ∀ a ∈ Ici (0 : ℝ), 0 ≤ V a)
    (hr : IsEulerLotkaRate V r) (hpc : ContinuousOn (reproductiveDensity V r) (Ici 0))
    (hps : HasCompactSupport ((Ici (0 : ℝ)).domRestrict (reproductiveDensity V r))) :
    Tendsto (uniformPotential r (reproductiveDensity V r)) (𝓝[>] 0)
      (𝓝 (reproductivePotential 1 V (reproductiveDensity V r))) := by
  simpa only [zero_add, sub_add_cancel] using (tendsto_uniformPotential_sub hV0 hr hpc hps).add
    (tendsto_const_nhds (x := reproductivePotential 1 V (reproductiveDensity V r)))

/-! ### Intended-domain non-vacuity check -/

/-- Non-constant triangular density `p(a) = 2 * (1 - a)` on `[0, 1]` and `0` elsewhere. -/
noncomputable def triangularAgeDensity (a : ℝ) : ℝ := if a ∈ Icc (0 : ℝ) 1 then 2 * (1 - a) else 0
/-- Pointwise evaluation formula for `triangularAgeDensity`. -/
@[simp, grind =] theorem triangularAgeDensity_apply (a : ℝ) :
    triangularAgeDensity a = if a ∈ Icc (0 : ℝ) 1 then 2 * (1 - a) else 0 := by rfl
/-- Joint verification of `triangularAgeDensity` on `[0, ∞)` and discontinuity on `ℝ`. -/
theorem triangularAgeDensity_properties : (∀ a ∈ Ici (0 : ℝ), 0 ≤ triangularAgeDensity a) ∧
    ContinuousOn triangularAgeDensity (Ici 0) ∧
    HasCompactSupport ((Ici (0 : ℝ)).domRestrict triangularAgeDensity) ∧
    (∫ a in Ici (0 : ℝ), triangularAgeDensity a = 1) ∧ ¬ Continuous triangularAgeDensity := by
  have hmax : ∀ a ∈ Ici (0 : ℝ), triangularAgeDensity a = max (2 * (1 - a)) 0 := fun a ha ↦ by
    rw [triangularAgeDensity_apply]; by_cases ha1 : a ≤ 1
    · simp only [show a ∈ Icc (0 : ℝ) 1 from ⟨ha, ha1⟩, ↓reduceIte]
      exact (max_eq_left (by linarith)).symm
    · simp only [show a ∉ Icc (0 : ℝ) 1 from fun h ↦ ha1 h.2, ↓reduceIte]
      exact (max_eq_right (by linarith)).symm
  refine ⟨fun a ha ↦ hmax a ha ▸ le_max_right _ _, ((continuous_const.mul
    (continuous_const.sub continuous_id)).max continuous_const).continuousOn.congr hmax,
    hasCompactSupport_domRestrict_Ici_iff.mpr ⟨1, zero_le_one, fun a ha ↦ by
      simp [triangularAgeDensity_apply, show a ∉ Icc (0 : ℝ) 1 from fun h ↦ not_le_of_gt ha h.2]⟩,
    ?_, ?_⟩
  · have hind : ∀ a ∈ Ici (0 : ℝ),
        triangularAgeDensity a = (Icc (0 : ℝ) 1).indicator (fun x ↦ 2 - 2 * x) a := fun a _ ↦ by
      simp [triangularAgeDensity_apply, Set.indicator_apply]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ici hind, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr Icc_subset_Ici_self,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_id'.const_mul 2).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]; norm_num
  · intro hcont; have h0 : triangularAgeDensity 0 = 2 := by simp [triangularAgeDensity_apply]
    have hneg : Tendsto triangularAgeDensity (𝓝[<] 0) (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with a (ha : a < 0)
      simp [triangularAgeDensity_apply, show a ∉ Icc (0 : ℝ) 1 from fun h ↦ not_le_of_gt ha h.1])
    linarith [tendsto_nhds_unique hneg
      (h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)]
/-- Fine-mesh corrected entropy and evolutionary entropy limits on `triangularAgeDensity`. -/
theorem tendsto_triangularAgeDensity_limits :
    Tendsto (fun h ↦ classShannonEntropy triangularAgeDensity h + Real.log h)
      (𝓝[>] 0) (𝓝 (cycleEntropy 1 triangularAgeDensity)) ∧
    Tendsto (uniformEvolutionaryEntropy triangularAgeDensity)
      (𝓝[>] 0) (𝓝 (evolutionaryEntropy 1 triangularAgeDensity)) :=
  let ⟨h0, hc, hs, hp, _⟩ := triangularAgeDensity_properties
  ⟨tendsto_corrected_entropy_continuous_limit h0 hc hs hp,
    tendsto_uniformEvolutionaryEntropy h0 hc hs hp⟩

end Papers.arxiv_2610_15466
