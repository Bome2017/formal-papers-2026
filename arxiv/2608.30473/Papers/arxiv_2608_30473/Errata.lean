module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Reiter Sørensen, Heidi Søgaard
   Christensen, Rasmus Rask Kragh Jørgensen, Martin Bøgsted, "Bounds on the Posterior-to-Prior
   Ratios for Inclusion Belief under Bounded Differential Privacy", arXiv:2608.30473,
   https://arxiv.org/abs/2608.30473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30473.InclusionBelief
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Concrete Real-Carrier Counterexamples for Statement Discrepancies
(`README.md#formalization-notes`)

Verified real-carrier counterexamples accompanying `README.md#formalization-notes` for
Sørensen, Christensen, Jørgensen, and Bøgsted (`arXiv:2608.30473v1`), proved under standard Lean
axioms on `PopulationDataset 3 2`, `populationGraph 3 2`, `DataReleaseMechanism`, and Lebesgue
`volume` on the standard Borel space `ℝ`:

1. **Left-endpoint boundary $\delta = \delta'$ in `\label{cor:adpPostPriorBounds}`**
   (`inclusionBelief.tex`, L189–193): `boundaryCounterexampleMech` satisfies
   `IsApproxDPMechanism (populationGraph 3 2) boundaryCounterexampleMech 0 (1 / 2)` and
   `∀ x, boundaryCounterexampleMech.law x ≪ volume`, yet at $\delta = \delta' = 1 / 2$ the
   denominator $\delta - \delta'$ vanishes,
   `¬ IsProbDPMechanism (populationGraph 3 2) boundaryCounterexampleMech 0 (1 / 2)`, and
   $P_x(S_x^\delta) = 1 > |X(I_i^c \cap \mathcal{A})|\, \delta = 1 / 2$
   (`cor_adpPostPriorBounds_delta_eq_counterexample`).
2. **Cardinality of $X(I_i^c \cap \mathcal{A})$** (`failingRisk.tex` L5 vs. `inclusionBelief.tex`
   L211): on `PopulationDataset 3 2` ($n = 3, m = 2$) under a full-support uniform prior with
   $i = 2$ and $x^- = \{0\}$, $|X(I_i^c \cap \mathcal{A})| = 1 = n - m \ne n - m + 1$, whereas
   $|X(\mathcal{A})| = 2 = n - m + 1$ (`ncard_compl_aux_counterexample`).
-/

public section

namespace Papers.arxiv_2608_30473

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## Shared Full-Support Prior on `PopulationDataset 3 2` -/

/-- Dataset $\{0, 1\}$ in `PopulationDataset 3 2`. -/
def pop32Dataset01 : PopulationDataset 3 2 := ⟨{0, 1}, by decide⟩
/-- Dataset $\{0, 2\}$ in `PopulationDataset 3 2`. -/
def pop32Dataset02 : PopulationDataset 3 2 := ⟨{0, 2}, by decide⟩
/-- Dataset $\{1, 2\}$ in `PopulationDataset 3 2`. -/
def pop32Dataset12 : PopulationDataset 3 2 := ⟨{1, 2}, by decide⟩

/-- Identity random-dataset map on `PopulationDataset 3 2`. -/
abbrev pop32Id : PopulationDataset 3 2 → PopulationDataset 3 2 := id

/-- Uniform probability measure on the three size-$2$ subsets of `Fin 3`. -/
noncomputable def uniformPop32Measure : Measure (PopulationDataset 3 2) :=
  (3⁻¹ : ℝ≥0∞) •
    (Measure.dirac pop32Dataset01 + Measure.dirac pop32Dataset02 + Measure.dirac pop32Dataset12)

/-- Unfolding formula for `uniformPop32Measure`. -/
theorem uniformPop32Measure_def :
    uniformPop32Measure =
      (3⁻¹ : ℝ≥0∞) • (Measure.dirac pop32Dataset01 + Measure.dirac pop32Dataset02 +
        Measure.dirac pop32Dataset12) := by rfl

/-- `uniformPop32Measure` is a probability measure on `PopulationDataset 3 2`. -/
instance instIsProbabilityMeasureUniformPop32 : IsProbabilityMeasure uniformPop32Measure := ⟨by
  simp only [uniformPop32Measure, smul_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩

private theorem uniformPop32Measure_real_pos_of_mem {S : Set (PopulationDataset 3 2)}
    (hmem : pop32Dataset01 ∈ S ∨ pop32Dataset02 ∈ S ∨ pop32Dataset12 ∈ S) :
    0 < uniformPop32Measure.real S := by
  have hm : MeasurableSet S := MeasurableSet.of_discrete
  rw [Measure.real, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr ?_, (measure_ne_top uniformPop32Measure S).lt_top⟩
  rcases hmem with h1 | h2 | h3
  · simp [uniformPop32Measure, smul_apply, add_apply, Measure.dirac_apply' _ hm,
      Set.indicator_of_mem h1]
  · simp [uniformPop32Measure, smul_apply, add_apply, Measure.dirac_apply' _ hm,
      Set.indicator_of_mem h2]
  · simp [uniformPop32Measure, smul_apply, add_apply, Measure.dirac_apply' _ hm,
      Set.indicator_of_mem h3]

/-! ## 1. Counterexample at $\delta = \delta'$ for `\label{cor:adpPostPriorBounds}` -/

private noncomputable def piecewiseMapHi (r : ℝ) : ℝ :=
  if r < 3 / 4 then (4 / 3 : ℝ) * r else (-2 : ℝ) + 4 * r

private noncomputable def piecewiseMapLo (r : ℝ) : ℝ :=
  if r < 1 / 4 then (0 : ℝ) + 4 * r else (2 / 3 : ℝ) + (4 / 3 : ℝ) * r

private theorem measurable_piecewiseMapHi : Measurable piecewiseMapHi := by
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.mul measurable_id)
    (measurable_const.add (measurable_const.mul measurable_id))

private theorem measurable_piecewiseMapLo : Measurable piecewiseMapLo := by
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.add (measurable_const.mul measurable_id))
    (measurable_const.add (measurable_const.mul measurable_id))

/-- Piecewise-uniform mechanism on `PopulationDataset 3 2` outputting in `ℝ`: datasets containing
`2` induce $\frac{3}{4}\mathrm{Unif}[0, 1) + \frac{1}{4}\mathrm{Unif}[1, 2]$, whereas datasets
excluding `2` induce $\frac{1}{4}\mathrm{Unif}[0, 1) + \frac{3}{4}\mathrm{Unif}[1, 2]$. -/
noncomputable def boundaryCounterexampleMech :
    DataReleaseMechanism (PopulationDataset 3 2) ℝ where
  toFun x u := if (2 : Fin 3) ∈ x.1 then piecewiseMapHi u else piecewiseMapLo u
  measurable_apply x := by
    by_cases h : (2 : Fin 3) ∈ x.1
    · simp only [h, ↓reduceIte]; exact measurable_piecewiseMapHi.comp measurable_subtype_coe
    · simp only [h, ↓reduceIte]; exact measurable_piecewiseMapLo.comp measurable_subtype_coe

/-- Pointwise evaluation of `boundaryCounterexampleMech`. -/
theorem boundaryCounterexampleMech_apply (x : PopulationDataset 3 2) (u : unitInterval) :
    boundaryCounterexampleMech x u =
      if (2 : Fin 3) ∈ x.1 then
        (if (u : ℝ) < 3 / 4 then (4 / 3 : ℝ) * (u : ℝ) else (-2 : ℝ) + 4 * (u : ℝ))
      else
        (if (u : ℝ) < 1 / 4 then (0 : ℝ) + 4 * (u : ℝ)
         else (2 / 3 : ℝ) + (4 / 3 : ℝ) * (u : ℝ)) := by rfl

private theorem volume_preimage_add_mul {a : ℝ} (ha : 0 < a) (b : ℝ) (E : Set ℝ) :
    (volume : Measure ℝ) ((fun r : ℝ ↦ b + a * r) ⁻¹' E) =
      ENNReal.ofReal a⁻¹ * (volume : Measure ℝ) E := by
  have hpre : (fun r : ℝ ↦ b + a * r) ⁻¹' E = (a * ·) ⁻¹' ((b + ·) ⁻¹' E) := by rfl
  rw [hpre, Real.volume_preimage_mul_left ha.ne', measure_preimage_add,
    abs_of_pos (inv_pos.mpr ha)]

private theorem law_boundaryCounterexampleMech_apply (x : PopulationDataset 3 2) {S : Set ℝ}
    (hS : MeasurableSet S) :
    boundaryCounterexampleMech.law x S =
      if (2 : Fin 3) ∈ x.1 then
        ENNReal.ofReal (3 / 4) * volume (S ∩ Set.Ico 0 1) +
          ENNReal.ofReal (1 / 4) * volume (S ∩ Set.Icc 1 2)
      else
        ENNReal.ofReal (1 / 4) * volume (S ∩ Set.Ico 0 1) +
          ENNReal.ofReal (3 / 4) * volume (S ∩ Set.Icc 1 2) := by
  rw [DataReleaseMechanism.law_eq_volume_Icc _ _ hS]
  by_cases hx : (2 : Fin 3) ∈ x.1
  · simp only [hx, ↓reduceIte]
    let A := (fun r : ℝ ↦ (0 : ℝ) + (4 / 3 : ℝ) * r) ⁻¹' (S ∩ Set.Ico 0 1)
    let B := (fun r : ℝ ↦ (-2 : ℝ) + 4 * r) ⁻¹' (S ∩ Set.Icc 1 2)
    have hset : {r : ℝ | ∃ hr : r ∈ Set.Icc (0 : ℝ) 1,
        boundaryCounterexampleMech x ⟨r, hr⟩ ∈ S} = A ∪ B := by
      ext r; simp only [Set.mem_ofPred, Set.mem_union, Set.mem_preimage, Set.mem_inter_iff,
        Set.mem_Icc, Set.mem_Ico, boundaryCounterexampleMech_apply, hx, ↓reduceIte, zero_add, A,
        B]
      constructor
      · rintro ⟨⟨hr0, hr1⟩, hSr⟩
        split_ifs at hSr with hlt
        · exact Or.inl ⟨hSr, by linarith, by linarith⟩
        · exact Or.inr ⟨hSr, by linarith, by linarith⟩
      · rintro (⟨hSr, h0, h1⟩ | ⟨hSr, h1, h2⟩) <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;>
          split_ifs <;> first | exact hSr | linarith
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun r hrA hrB ↦ by
      simp only [A, B, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc] at hrA hrB
      linarith
    have hBm : MeasurableSet B :=
      (measurable_const.add (measurable_const.mul measurable_id)) (hS.inter measurableSet_Icc)
    rw [hset, measure_union hdisj hBm, volume_preimage_add_mul (by norm_num) 0,
      volume_preimage_add_mul (by norm_num) (-2)]
    norm_num
  · simp only [hx, ↓reduceIte]
    let A := (fun r : ℝ ↦ (0 : ℝ) + 4 * r) ⁻¹' (S ∩ Set.Ico 0 1)
    let B := (fun r : ℝ ↦ (2 / 3 : ℝ) + (4 / 3 : ℝ) * r) ⁻¹' (S ∩ Set.Icc 1 2)
    have hset : {r : ℝ | ∃ hr : r ∈ Set.Icc (0 : ℝ) 1,
        boundaryCounterexampleMech x ⟨r, hr⟩ ∈ S} = A ∪ B := by
      ext r; simp only [Set.mem_ofPred, Set.mem_union, Set.mem_preimage, Set.mem_inter_iff,
        Set.mem_Icc, Set.mem_Ico, boundaryCounterexampleMech_apply, hx, ↓reduceIte, A, B]
      constructor
      · rintro ⟨⟨hr0, hr1⟩, hSr⟩
        split_ifs at hSr with hlt
        · exact Or.inl ⟨hSr, by linarith, by linarith⟩
        · exact Or.inr ⟨hSr, by linarith, by linarith⟩
      · rintro (⟨hSr, h0, h1⟩ | ⟨hSr, h1, h2⟩) <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;>
          split_ifs <;> first | exact hSr | linarith
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun r hrA hrB ↦ by
      simp only [A, B, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc] at hrA hrB
      linarith
    have hBm : MeasurableSet B :=
      (measurable_const.add (measurable_const.mul measurable_id)) (hS.inter measurableSet_Icc)
    rw [hset, measure_union hdisj hBm, volume_preimage_add_mul (by norm_num) 0,
      volume_preimage_add_mul (by norm_num) (2 / 3)]
    norm_num

private theorem law_real_boundaryCounterexampleMech (x : PopulationDataset 3 2) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (boundaryCounterexampleMech.law x).real S =
      if (2 : Fin 3) ∈ x.1 then
        (3 / 4 : ℝ) * volume.real (S ∩ Set.Ico 0 1) +
          (1 / 4 : ℝ) * volume.real (S ∩ Set.Icc 1 2)
      else
        (1 / 4 : ℝ) * volume.real (S ∩ Set.Ico 0 1) +
          (3 / 4 : ℝ) * volume.real (S ∩ Set.Icc 1 2) := by
  have h1 : volume (S ∩ Set.Ico (0 : ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono Set.inter_subset_right)
  have h2 : volume (S ∩ Set.Icc (1 : ℝ) 2) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono Set.inter_subset_right)
  rw [Measure.real, law_boundaryCounterexampleMech_apply x hS]
  split_ifs <;>
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)] <;> rfl

/-- Counterexample at the left endpoint $\delta = \delta'$ of `\label{cor:adpPostPriorBounds}`:
`boundaryCounterexampleMech` satisfies $(0, 1/2)$-ADP with `M.law x ≪ volume` on `ℝ` under
`uniformPop32Measure`, yet at $\delta = \delta' = 1/2$ the denominator $\delta - \delta'$ is
zero, `boundaryCounterexampleMech` fails $(0, 1/2)$-pDP, and the union bad-region probability is
$1 > |X(I_i^c \cap \mathcal{A})|\, \delta = 1/2$. -/
theorem cor_adpPostPriorBounds_delta_eq_counterexample :
    IsProbabilityMeasure uniformPop32Measure ∧
      0 < uniformPop32Measure.real (inclusionEvent pop32Id 2 ∩ auxEvent pop32Id {0}) ∧
      0 < uniformPop32Measure.real ((inclusionEvent pop32Id 2)ᶜ ∩ auxEvent pop32Id {0}) ∧
      pop32Dataset02 ∈ pop32Id '' (inclusionEvent pop32Id 2 ∩ auxEvent pop32Id {0}) ∧
      (∀ x, boundaryCounterexampleMech.law x ≪ (volume : Measure ℝ)) ∧
      IsApproxDPMechanism (populationGraph 3 2) boundaryCounterexampleMech 0 (1 / 2) ∧
      ((1 / 2 : ℝ) - (1 / 2 : ℝ) = 0) ∧
      ¬ IsProbDPMechanism (populationGraph 3 2) boundaryCounterexampleMech 0 (1 / 2) ∧
      ((pop32Id '' ((inclusionEvent pop32Id 2)ᶜ ∩ auxEvent pop32Id {0})).ncard : ℝ) * (1 / 2) <
        (boundaryCounterexampleMech.law pop32Dataset02).real
          (unionBadRegion 0 boundaryCounterexampleMech pop32Id 2 {0} pop32Dataset02) := by
  have hinc : pop32Dataset02 ∈ inclusionEvent pop32Id 2 ∩ auxEvent pop32Id {0} := by
    simp [mem_inclusionEvent, mem_auxEvent, pop32Dataset02]
  have hcompl : pop32Dataset01 ∈ (inclusionEvent pop32Id 2)ᶜ ∩ auxEvent pop32Id {0} := by
    simp [mem_inclusionEvent, mem_auxEvent, pop32Dataset01]
  have hdom : ∀ x, boundaryCounterexampleMech.law x ≪ (volume : Measure ℝ) := fun x ↦
    Measure.AbsolutelyContinuous.mk fun S hS hvol ↦ by
      have h1 : volume (S ∩ Set.Ico (0 : ℝ) 1) = 0 :=
        measure_mono_null Set.inter_subset_left hvol
      have h2 : volume (S ∩ Set.Icc (1 : ℝ) 2) = 0 :=
        measure_mono_null Set.inter_subset_left hvol
      rw [law_boundaryCounterexampleMech_apply x hS, h1, h2]; split_ifs <;> simp
  have hadp : IsApproxDPMechanism (populationGraph 3 2) boundaryCounterexampleMech 0 (1 / 2) := by
    rw [isApproxDPMechanism_iff]
    refine ⟨le_rfl, by norm_num, fun x x' _ S hS ↦ ?_⟩
    have ha0 : 0 ≤ volume.real (S ∩ Set.Ico (0 : ℝ) 1) := measureReal_nonneg
    have hb0 : 0 ≤ volume.real (S ∩ Set.Icc (1 : ℝ) 2) := measureReal_nonneg
    have ha1 : volume.real (S ∩ Set.Ico (0 : ℝ) 1) ≤ 1 := by
      calc volume.real (S ∩ Set.Ico (0 : ℝ) 1)
          ≤ volume.real (Set.Ico (0 : ℝ) 1) :=
              measureReal_mono Set.inter_subset_right (by simp [Real.volume_Ico])
        _ = 1 := by simp [Measure.real, Real.volume_Ico]
    have hb1 : volume.real (S ∩ Set.Icc (1 : ℝ) 2) ≤ 1 := by
      calc volume.real (S ∩ Set.Icc (1 : ℝ) 2)
          ≤ volume.real (Set.Icc (1 : ℝ) 2) :=
              measureReal_mono Set.inter_subset_right (by simp [Real.volume_Icc])
        _ = 1 := by norm_num [Measure.real, Real.volume_Icc]
    rw [law_real_boundaryCounterexampleMech x hS, law_real_boundaryCounterexampleMech x' hS,
      Real.exp_zero, one_mul]
    split_ifs <;> linarith
  have hbad_eq_one : ∀ {B : Set ℝ},
      InformationTheory.IsProbabilisticBadRegion 0
        (boundaryCounterexampleMech.law pop32Dataset02)
        (boundaryCounterexampleMech.law pop32Dataset01) B →
      (boundaryCounterexampleMech.law pop32Dataset02).real B = 1 := by
    intro B hBad
    have hBm := hBad.measurableSet
    have hd2 : (2 : Fin 3) ∈ pop32Dataset02.1 := by decide
    have hd1 : (2 : Fin 3) ∉ pop32Dataset01.1 := by decide
    have heq_on : ∀ {S : Set ℝ}, MeasurableSet S →
        (boundaryCounterexampleMech.law pop32Dataset02).real (S \ B) =
          (boundaryCounterexampleMech.law pop32Dataset01).real (S \ B) := fun {S} hS ↦ by
      have hle1 := hBad.exp_neg_mul_le hS
      have hle2 := hBad.le_exp_mul hS
      rw [neg_zero] at hle1
      rw [Real.exp_zero, one_mul] at hle1 hle2
      exact le_antisymm hle2 hle1
    have hIco_zero : volume.real (Set.Ico (0 : ℝ) 1 \ B) = 0 := by
      have h := heq_on (S := Set.Ico (0 : ℝ) 1) measurableSet_Ico
      rw [law_real_boundaryCounterexampleMech pop32Dataset02 (measurableSet_Ico.diff hBm),
        law_real_boundaryCounterexampleMech pop32Dataset01 (measurableSet_Ico.diff hBm)] at h
      simp only [hd2, hd1, ↓reduceIte] at h
      have hemp : (Set.Ico (0 : ℝ) 1 \ B) ∩ Set.Icc 1 2 = ∅ :=
        Set.eq_empty_of_forall_notMem fun r ⟨⟨hr, _⟩, hr2⟩ ↦ by linarith [hr.2, hr2.1]
      have hidem : (Set.Ico (0 : ℝ) 1 \ B) ∩ Set.Ico 0 1 = Set.Ico 0 1 \ B :=
        Set.inter_eq_left.mpr Set.sdiff_subset
      rw [hemp, hidem, measureReal_empty] at h; linarith
    have hIcc_zero : volume.real (Set.Icc (1 : ℝ) 2 \ B) = 0 := by
      have h := heq_on (S := Set.Icc (1 : ℝ) 2) measurableSet_Icc
      rw [law_real_boundaryCounterexampleMech pop32Dataset02 (measurableSet_Icc.diff hBm),
        law_real_boundaryCounterexampleMech pop32Dataset01 (measurableSet_Icc.diff hBm)] at h
      simp only [hd2, hd1, ↓reduceIte] at h
      have hemp : (Set.Icc (1 : ℝ) 2 \ B) ∩ Set.Ico 0 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun r ⟨⟨hr, _⟩, hr1⟩ ↦ by linarith [hr.1, hr1.2]
      have hidem : (Set.Icc (1 : ℝ) 2 \ B) ∩ Set.Icc 1 2 = Set.Icc 1 2 \ B :=
        Set.inter_eq_left.mpr Set.sdiff_subset
      rw [hemp, hidem, measureReal_empty] at h; linarith
    have hB_Ico : volume.real (B ∩ Set.Ico (0 : ℝ) 1) = 1 := by
      have hsp := measureReal_sdiff_add_inter (μ := volume) (s := Set.Ico (0 : ℝ) 1) hBm
        (by simp [Real.volume_Ico])
      have hv : volume.real (Set.Ico (0 : ℝ) 1) = 1 := by simp [Measure.real, Real.volume_Ico]
      rw [Set.inter_comm] at hsp; linarith
    have hB_Icc : volume.real (B ∩ Set.Icc (1 : ℝ) 2) = 1 := by
      have hsp := measureReal_sdiff_add_inter (μ := volume) (s := Set.Icc (1 : ℝ) 2) hBm
        (by simp [Real.volume_Icc])
      have hv : volume.real (Set.Icc (1 : ℝ) 2) = 1 := by norm_num [Measure.real, Real.volume_Icc]
      rw [Set.inter_comm] at hsp; linarith
    rw [law_real_boundaryCounterexampleMech pop32Dataset02 hBm]
    simp [hd2, hB_Ico, hB_Icc]; norm_num
  have hnot_pdp :
      ¬ IsProbDPMechanism (populationGraph 3 2) boundaryCounterexampleMech 0 (1 / 2) := by
    intro hpdp
    rcases (isProbDPMechanism_iff _ _ _ _).mp hpdp with ⟨_, _, hdp⟩
    have hd : dataUniverseDist (populationGraph 3 2) pop32Dataset02 pop32Dataset01 = 1 :=
      dataUniverseDist_eq_one_of_mem_inclusion_of_mem_compl_aux (X := pop32Id) (by decide)
        (by decide) (by decide) ⟨pop32Dataset02, hinc, rfl⟩ ⟨pop32Dataset01, hcompl, rfl⟩
    rcases hdp pop32Dataset02 pop32Dataset01 hd with ⟨B, hBad, hle⟩
    linarith [hbad_eq_one hBad]
  have hunion_one :
      ((pop32Id '' ((inclusionEvent pop32Id 2)ᶜ ∩ auxEvent pop32Id {0})).ncard : ℝ) * (1 / 2) <
        (boundaryCounterexampleMech.law pop32Dataset02).real
          (unionBadRegion 0 boundaryCounterexampleMech pop32Id 2 {0} pop32Dataset02) := by
    have hncard : (pop32Id '' ((inclusionEvent pop32Id 2)ᶜ ∩ auxEvent pop32Id {0})).ncard ≤
        3 - 2 := ncard_image_compl_aux_le pop32Id (by decide) (by decide) (by decide)
    have hmin_one : (boundaryCounterexampleMech.law pop32Dataset02).real
        (InformationTheory.minimalBadRegion 0
          (boundaryCounterexampleMech.law pop32Dataset02)
          (boundaryCounterexampleMech.law pop32Dataset01)) = 1 :=
      hbad_eq_one (InformationTheory.isProbabilisticBadRegion_minimalBadRegion 0 _ _)
    have hsub : InformationTheory.minimalBadRegion 0
        (boundaryCounterexampleMech.law pop32Dataset02)
        (boundaryCounterexampleMech.law pop32Dataset01) ⊆
          unionBadRegion 0 boundaryCounterexampleMech pop32Id 2 {0} pop32Dataset02 := by
      intro t ht; rw [mem_unionBadRegion]
      exact ⟨pop32Dataset01, ⟨pop32Dataset01, hcompl, rfl⟩, ht⟩
    have hge : 1 ≤ (boundaryCounterexampleMech.law pop32Dataset02).real
        (unionBadRegion 0 boundaryCounterexampleMech pop32Id 2 {0} pop32Dataset02) :=
      hmin_one ▸ measureReal_mono hsub (measure_ne_top _ _)
    have hc :
        ((pop32Id '' ((inclusionEvent pop32Id 2)ᶜ ∩ auxEvent pop32Id {0})).ncard : ℝ) ≤ 1 := by
      exact_mod_cast hncard
    linarith
  exact ⟨inferInstance, uniformPop32Measure_real_pos_of_mem (Or.inr (Or.inl hinc)),
    uniformPop32Measure_real_pos_of_mem (Or.inl hcompl), ⟨pop32Dataset02, hinc, rfl⟩, hdom, hadp,
    by norm_num, hnot_pdp, hunion_one⟩

/-! ## 2. Cardinality Discrepancy $|X(I_i^c \cap \mathcal{A})| = n - m$ vs. $n - m + 1$ -/

/-- On `PopulationDataset 3 2` ($n = 3, m = 2$) under the full-support uniform prior
`uniformPop32Measure` with $i = 2$ and $x^- = \{0\}$, the non-inclusion completion set
$X(I_i^c \cap \mathcal{A})$ has cardinality $1 = n - m \ne n - m + 1$, whereas the full auxiliary
completion set $X(\mathcal{A})$ has cardinality $2 = n - m + 1$. -/
theorem ncard_compl_aux_counterexample :
    (∀ x' : PopulationDataset 3 2, 0 < uniformPop32Measure.real (pop32Id ⁻¹' {x'})) ∧
      (pop32Id '' ((inclusionEvent pop32Id 2)ᶜ ∩ auxEvent pop32Id {0})).ncard = 3 - 2 ∧
      (pop32Id '' ((inclusionEvent pop32Id 2)ᶜ ∩ auxEvent pop32Id {0})).ncard ≠ 3 - 2 + 1 ∧
      (pop32Id '' auxEvent pop32Id {0}).ncard = 3 - 2 + 1 := by
  have hall : ∀ x' : PopulationDataset 3 2,
      x' = pop32Dataset01 ∨ x' = pop32Dataset02 ∨ x' = pop32Dataset12 := by decide
  have hfull : ∀ x' : PopulationDataset 3 2, 0 < uniformPop32Measure.real (pop32Id ⁻¹' {x'}) := by
    intro x'
    rcases hall x' with rfl | rfl | rfl
    · exact uniformPop32Measure_real_pos_of_mem (Or.inl rfl)
    · exact uniformPop32Measure_real_pos_of_mem (Or.inr (Or.inl rfl))
    · exact uniformPop32Measure_real_pos_of_mem (Or.inr (Or.inr rfl))
  have hcompl_card : (pop32Id '' ((inclusionEvent pop32Id 2)ᶜ ∩ auxEvent pop32Id {0})).ncard =
      3 - 2 :=
    ncard_image_compl_aux_eq uniformPop32Measure (by decide) (by decide) (by decide)
      fun x' _ ↦ hfull x'
  have haux_iff : ∀ x' : PopulationDataset 3 2,
      ({0} : Finset (Fin 3)) ⊆ x'.1 ↔ x' = pop32Dataset01 ∨ x' = pop32Dataset02 := by decide
  have haux_eq : pop32Id '' auxEvent pop32Id {0} =
      ({pop32Dataset01, pop32Dataset02} : Set (PopulationDataset 3 2)) := by
    ext x'
    dsimp only [pop32Id]
    rw [Set.image_id, mem_auxEvent, id_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact haux_iff x'
  have hne : pop32Dataset01 ≠ pop32Dataset02 := by decide
  have haux_card : (pop32Id '' auxEvent pop32Id {0}).ncard = 3 - 2 + 1 := by
    rw [haux_eq, Set.ncard_pair hne]
  exact ⟨hfull, hcompl_card, by omega, haux_card⟩

end Papers.arxiv_2608_30473

end
