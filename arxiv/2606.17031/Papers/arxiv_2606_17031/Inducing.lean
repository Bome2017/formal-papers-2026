module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhod Haydarov, Shirali Kadyrov,
   Mirmukhsin Makhmudov, Khudoyor Mamayusupov, "Effective Intrinsic Ergodicity for renewal-type
   potentials on S-gap shifts", arXiv:2606.17031, https://arxiv.org/abs/2606.17031v1, DOI:
   https://doi.org/10.1007/s00605-026-02255-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Affinity
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CountableShift
public import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteUpperBound
public import Papers.arxiv_2606_17031.Defs
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Inducing on $[1]$, Kac--Abramov Formulas, and Fixed-Point Atom Splitting

Formalization of Section 2 (`\label{sec:inducing}`) of Haydarov, Kadyrov, Makhmudov, and
Mamayusupov, *Effective Intrinsic Ergodicity for renewal-type potentials on $S$-gap shifts*:
- Sweep identity $\bigcup_{j \ge 0} \sigma^{-j}[1] = X_S \setminus \{0^\infty\}$
  (`iUnion_preimage_cylinderOne`, `\eqref{eq:sweep}`).
- Induced measure construction on $Y_S = S^{\mathbb{N}_0}$ via $\pi^{-1}$ on recurrent points of
  $[1]$, Kac's return-time formula, Abramov's entropy formula, tower-lift integral identity, and
  converse (`kac_abramov_forward`, `kac_abramov_converse`, `\label{lem:kac-abramov}`,
  `\eqref{eq:induced-integral}`).
- Splitting off the fixed-point atom at $0^\infty$ (`atom_splitting`, `defect_splitting`,
  `\label{lem:atom-splitting}`, `\eqref{eq:defect-splitting}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_17031

/-! ### Sweep identity `\eqref{eq:sweep}` -/

/-- Sweep decomposition $\bigcup_{j \ge 0} \sigma^{-j}[1] = X_S \setminus \{0^\infty\}$
(`\eqref{eq:sweep}`). -/
theorem iUnion_preimage_cylinderOne (S : Set ℕ) :
    (⋃ j : ℕ, (sGapShift S)^[j] ⁻¹' cylinderOne S) = Set.univ \ {zeroSeq S} := by
  ext x
  simp only [mem_iUnion, mem_preimage, mem_cylinderOne_iff, sGapShift_iterate_apply, zero_add,
    Set.mem_sdiff, mem_univ, true_and, mem_singleton_iff, Subtype.ext_iff, funext_iff, coe_zeroSeq]
  constructor
  · rintro ⟨j, hj⟩ hzero
    have := hzero j
    rw [hj] at this
    cases this
  · intro hne
    by_contra hno
    push Not at hno
    apply hne
    intro j
    exact Bool.eq_false_iff.mpr (hno j)

/-! ### Splitting off the fixed point `\label{lem:atom-splitting}` -/

/-- The atom weight $a = \mu(\{0^\infty\})$ of a measure $\mu$ on $X_S$. -/
@[expose] def atomWeight {S : Set ℕ} (μ : Measure (SGapSpace S)) : ℝ :=
  μ.real {zeroSeq S}

/-- The non-atomic weight $\beta = 1 - \mu(\{0^\infty\})$ of a probability measure on $X_S$. -/
@[expose] def nonAtomWeight {S : Set ℕ} (μ : Measure (SGapSpace S)) : ℝ :=
  1 - atomWeight μ

/-- Conditional measure $\widetilde{\mu} = (\mu - a\delta_{0^\infty}) / \beta$ after removing
the fixed-point atom at $0^\infty$ (`\label{lem:atom-splitting}`). -/
@[expose] def splitOffZeroSeq {S : Set ℕ} (μ : Measure (SGapSpace S)) :
    Measure (SGapSpace S) :=
  (ENNReal.ofReal (nonAtomWeight μ))⁻¹ •
    (μ.restrict ({zeroSeq S}ᶜ))

lemma splitOffZeroSeq_apply {S : Set ℕ} (μ : Measure (SGapSpace S)) {A : Set (SGapSpace S)}
    (hA : MeasurableSet A) :
    splitOffZeroSeq μ A =
      (ENNReal.ofReal (nonAtomWeight μ))⁻¹ * μ (A \ {zeroSeq S}) := by
  simp [splitOffZeroSeq, Measure.restrict_apply hA, Set.sdiff_eq]

lemma atomWeight_nonneg {S : Set ℕ} (μ : Measure (SGapSpace S)) :
    0 ≤ atomWeight μ := measureReal_nonneg

lemma atomWeight_le_one {S : Set ℕ} (μ : Measure (SGapSpace S)) [IsProbabilityMeasure μ] :
    atomWeight μ ≤ 1 := by
  simp [atomWeight]

lemma nonAtomWeight_eq_measureReal_compl {S : Set ℕ} (μ : Measure (SGapSpace S))
    [IsProbabilityMeasure μ] :
    nonAtomWeight μ = μ.real ({zeroSeq S}ᶜ) := by
  have hsum := probReal_add_probReal_compl (μ := μ) (measurableSet_singleton (zeroSeq S))
  rw [nonAtomWeight, atomWeight]
  linarith

/-- Properties of the conditional measure $\widetilde{\mu}$ obtained by splitting off the
fixed-point atom at $0^\infty$. -/
theorem splitOffZeroSeq_props {S : Set ℕ} {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hβ : 0 < nonAtomWeight μ) :
    IsProbabilityMeasure (splitOffZeroSeq μ) ∧
      MeasurePreserving (sGapShift S) (splitOffZeroSeq μ) (splitOffZeroSeq μ) ∧
      splitOffZeroSeq μ {zeroSeq S} = 0 ∧
      μ = ENNReal.ofReal (atomWeight μ) • Measure.dirac (zeroSeq S) +
        ENNReal.ofReal (nonAtomWeight μ) • splitOffZeroSeq μ := by
  have ha0 : 0 ≤ atomWeight μ := atomWeight_nonneg μ
  have hcompl_eq : μ ({zeroSeq S}ᶜ) = ENNReal.ofReal (nonAtomWeight μ) := by
    rw [nonAtomWeight_eq_measureReal_compl, ofReal_measureReal (measure_ne_top μ _)]
  have hβ_ne0 : ENNReal.ofReal (nonAtomWeight μ) ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
  have hβ_top : ENNReal.ofReal (nonAtomWeight μ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure (splitOffZeroSeq μ) := by
    refine ⟨?_⟩
    rw [splitOffZeroSeq_apply μ MeasurableSet.univ, ← Set.compl_eq_univ_sdiff, hcompl_eq,
      ENNReal.inv_mul_cancel hβ_ne0 hβ_top]
  have hzero : splitOffZeroSeq μ {zeroSeq S} = 0 := by
    rw [splitOffZeroSeq_apply μ (measurableSet_singleton _), Set.sdiff_self, measure_empty,
      mul_zero]
  have hdecomp : μ = ENNReal.ofReal (atomWeight μ) • Measure.dirac (zeroSeq S) +
      ENNReal.ofReal (nonAtomWeight μ) • splitOffZeroSeq μ := by
    ext A hA
    rw [add_apply, smul_apply, smul_apply,
      splitOffZeroSeq_apply μ hA, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hβ_ne0 hβ_top, one_mul,
      Measure.dirac_apply' _ hA, atomWeight, ofReal_measureReal (measure_ne_top μ _)]
    by_cases hx : zeroSeq S ∈ A
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      have hunion : {zeroSeq S} ∪ (A \ {zeroSeq S}) = A :=
        union_sdiff_cancel (singleton_subset_iff.mpr hx)
      have hdisj : Disjoint ({zeroSeq S} : Set (SGapSpace S)) (A \ {zeroSeq S}) :=
        disjoint_sdiff_self_right
      conv_lhs => rw [← hunion]
      exact measure_union hdisj (hA.diff (measurableSet_singleton _))
    · rw [indicator_of_notMem hx, mul_zero, zero_add,
        Set.sdiff_singleton_eq_self hx]
  have hmp_dirac : MeasurePreserving (sGapShift S)
      (Measure.dirac (zeroSeq S)) (Measure.dirac (zeroSeq S)) :=
    measurePreserving_dirac_of_eq (measurable_sGapShift S) (sGapShift_zeroSeq S)
  have hmp_tilde : MeasurePreserving (sGapShift S) (splitOffZeroSeq μ) (splitOffZeroSeq μ) := by
    refine ⟨measurable_sGapShift S, ?_⟩
    have hmap : μ.map (sGapShift S) =
        ENNReal.ofReal (atomWeight μ) • (Measure.dirac (zeroSeq S)).map (sGapShift S) +
          ENNReal.ofReal (nonAtomWeight μ) • (splitOffZeroSeq μ).map (sGapShift S) := by
      conv_lhs => rw [hdecomp]
      rw [Measure.map_add _ _ (measurable_sGapShift S),
        Measure.map_smul _ (measurable_sGapShift S).aemeasurable,
        Measure.map_smul _ (measurable_sGapShift S).aemeasurable]
    rw [hμ.map_eq, hmp_dirac.map_eq] at hmap
    have hfin_atom : ∀ B : Set (SGapSpace S),
        (ENNReal.ofReal (atomWeight μ) • Measure.dirac (zeroSeq S)) B ≠ ⊤ := fun B => by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ B)
    ext A hA
    have hA1 : μ A =
        ENNReal.ofReal (atomWeight μ) * Measure.dirac (zeroSeq S) A +
          ENNReal.ofReal (nonAtomWeight μ) * splitOffZeroSeq μ A := by
      conv_lhs => rw [hdecomp]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hA2 : μ A =
        ENNReal.ofReal (atomWeight μ) * Measure.dirac (zeroSeq S) A +
          ENNReal.ofReal (nonAtomWeight μ) * (splitOffZeroSeq μ).map (sGapShift S) A := by
      have h := congrFun (congrArg DFunLike.coe hmap) A
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at h
      exact h
    have hcancel : ENNReal.ofReal (nonAtomWeight μ) * (splitOffZeroSeq μ).map (sGapShift S) A =
        ENNReal.ofReal (nonAtomWeight μ) * splitOffZeroSeq μ A :=
      (ENNReal.add_right_inj (hfin_atom A)).mp (hA2.symm.trans hA1)
    exact (ENNReal.mul_right_inj hβ_ne0 hβ_top).mp hcancel
  exact ⟨hprob, hmp_tilde, hzero, hdecomp⟩

/-- Every shift-invariant probability measure on $X_S$ has finite Kolmogorov–Sinai entropy
(at most $\log 2$). -/
theorem kolmogorovSinaiEntropy_sGapShift_lt_top {S : Set ℕ} {μ : Measure (SGapSpace S)}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving (sGapShift S) μ μ) :
    kolmogorovSinaiEntropy (sGapShift S) μ < ⊤ := by
  let P₀ : Finpartition (Set.univ : Set (SGapSpace S)) :=
    Finpartition.bipartition (cylinderOne S)
  refine hμ.kolmogorovSinaiEntropy_lt_top_of_generateFrom_eq (P := P₀) ?_
  have hsub : Subtype.instMeasurableSpace =
      MeasurableSpace.comap (Subtype.val : SGapSpace S → ℕ → Bool) MeasurableSpace.pi := rfl
  rw [hsub, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j => ?_
    rw [MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
    intro s _
    have hfin : Set.Finite s := Set.toFinite s
    have hUnion : s = ⋃ b ∈ s, ({b} : Set Bool) := by ext b; simp
    rw [MeasurableSpace.map_def, hUnion, Set.preimage_iUnion₂]
    refine @MeasurableSet.biUnion _ _ (MeasurableSpace.generateFrom _) _ _ hfin.countable
      fun b _ => ?_
    cases b
    · have hpre : ((fun b : ℕ → Bool => b j) ∘ Subtype.val) ⁻¹' {false} =
          (sGapShift S)^[j] ⁻¹' (cylinderOne S)ᶜ := by
        ext x; simp [mem_cylinderOne_iff, sGapShift_iterate_apply]
      rw [hpre]
      by_cases hemp : (sGapShift S)^[j] ⁻¹' (cylinderOne S)ᶜ = ∅
      · rw [hemp]; exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
      · refine @MeasurableSpace.measurableSet_generateFrom _ _ _ (Set.mem_iUnion.mpr ⟨j, ?_⟩)
        rw [Finset.mem_coe, Finpartition.mem_parts_preimage_iff]
        refine ⟨hemp, (cylinderOne S)ᶜ, ?_, rfl⟩
        rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun h => hemp (by simp [h]), Or.inr rfl⟩
    · have hpre : ((fun b : ℕ → Bool => b j) ∘ Subtype.val) ⁻¹' {true} =
          (sGapShift S)^[j] ⁻¹' cylinderOne S := by
        ext x; simp [mem_cylinderOne_iff, sGapShift_iterate_apply]
      rw [hpre]
      by_cases hemp : (sGapShift S)^[j] ⁻¹' cylinderOne S = ∅
      · rw [hemp]; exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
      · refine @MeasurableSpace.measurableSet_generateFrom _ _ _ (Set.mem_iUnion.mpr ⟨j, ?_⟩)
        rw [Finset.mem_coe, Finpartition.mem_parts_preimage_iff]
        refine ⟨hemp, cylinderOne S, ?_, rfl⟩
        rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert]
        refine ⟨fun h => hemp (by simp [h]), Or.inl rfl⟩
  · refine MeasurableSpace.generateFrom_le fun A hA => ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
    rw [Finset.mem_coe, Finpartition.mem_parts_preimage_iff] at hj
    obtain ⟨_, B, hB, rfl⟩ := hj
    have hBm : MeasurableSet B :=
      Finpartition.measurableSet_of_mem_bipartition (measurableSet_cylinderOne S) hB
    rw [← MeasurableSpace.comap_iSup, ← MeasurableSpace.pi, ← hsub]
    exact (measurable_sGapShift S).iterate j hBm

private lemma kolmogorovSinaiEntropy_splitOffZeroSeq {S : Set ℕ} {μ : Measure (SGapSpace S)}
    [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hβ : 0 < nonAtomWeight μ) :
    (kolmogorovSinaiEntropy (sGapShift S) μ).toReal =
      nonAtomWeight μ * (kolmogorovSinaiEntropy (sGapShift S) (splitOffZeroSeq μ)).toReal := by
  obtain ⟨hprob, hmp_tilde, _, hdecomp⟩ := splitOffZeroSeq_props hμ hβ
  have ha0 : 0 ≤ atomWeight μ := atomWeight_nonneg μ
  have hab : atomWeight μ + nonAtomWeight μ = 1 := by simp [nonAtomWeight]
  have hmp_dirac : MeasurePreserving (sGapShift S)
      (Measure.dirac (zeroSeq S)) (Measure.dirac (zeroSeq S)) :=
    measurePreserving_dirac_of_eq (measurable_sGapShift S) (sGapShift_zeroSeq S)
  have hent_tilde_lt : kolmogorovSinaiEntropy (sGapShift S) (splitOffZeroSeq μ) < ⊤ :=
    kolmogorovSinaiEntropy_sGapShift_lt_top hmp_tilde
  have hmix := hmp_dirac.kolmogorovSinaiEntropy_toReal_mix_eq hmp_tilde
    (by simp [kolmogorovSinaiEntropy_dirac]) hent_tilde_lt ha0 hβ.le hab
  have hks_eq : kolmogorovSinaiEntropy (sGapShift S)
      (ENNReal.ofReal (atomWeight μ) • Measure.dirac (zeroSeq S) +
        ENNReal.ofReal (nonAtomWeight μ) • splitOffZeroSeq μ) =
      kolmogorovSinaiEntropy (sGapShift S) μ :=
    congrArg (fun m => kolmogorovSinaiEntropy (sGapShift S) m) hdecomp.symm
  rw [hks_eq, kolmogorovSinaiEntropy_dirac, ENNReal.toReal_zero, mul_zero, zero_add] at hmix
  exact hmix

/-- **Atom splitting (`\label{lem:atom-splitting}`)**: for $\mu \in \mathcal{M}_\sigma(X_S)$ with
$\beta = 1 - \mu(\{0^\infty\}) > 0$, $\widetilde{\mu}$ is a $\sigma$-invariant probability
measure with $\widetilde{\mu}(\{0^\infty\}) = 0$, $\mu = a\delta_{0^\infty} + \beta\widetilde{\mu}$,
and $h_\mu(\sigma) + \int \phi\,d\mu = \beta\bigl(h_{\widetilde{\mu}}(\sigma) +
\int \phi\,d\widetilde{\mu}\bigr) + a\phi(0^\infty)$. -/
theorem atom_splitting {S : Set ℕ} {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hβ : 0 < nonAtomWeight μ)
    {ϕ : SGapSpace S → ℝ} (hϕ : Continuous ϕ) :
    IsProbabilityMeasure (splitOffZeroSeq μ) ∧
      MeasurePreserving (sGapShift S) (splitOffZeroSeq μ) (splitOffZeroSeq μ) ∧
      splitOffZeroSeq μ {zeroSeq S} = 0 ∧
      μ = ENNReal.ofReal (atomWeight μ) • Measure.dirac (zeroSeq S) +
        ENNReal.ofReal (nonAtomWeight μ) • splitOffZeroSeq μ ∧
      (kolmogorovSinaiEntropy (sGapShift S) μ).toReal + ∫ x, ϕ x ∂μ =
        nonAtomWeight μ *
          ((kolmogorovSinaiEntropy (sGapShift S) (splitOffZeroSeq μ)).toReal +
            ∫ x, ϕ x ∂(splitOffZeroSeq μ)) +
          atomWeight μ * ϕ (zeroSeq S) := by
  obtain ⟨hprob, hmp_tilde, hzero, hdecomp⟩ := splitOffZeroSeq_props hμ hβ
  have ha0 : 0 ≤ atomWeight μ := atomWeight_nonneg μ
  have hks_mix := kolmogorovSinaiEntropy_splitOffZeroSeq hμ hβ
  have hϕ_int_tilde : Integrable ϕ (splitOffZeroSeq μ) := hϕ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace ϕ)
  have hϕ_int_dirac : Integrable ϕ (Measure.dirac (zeroSeq S)) := integrable_dirac (by simp)
  have hint_eq : ∫ x, ϕ x ∂μ =
      ∫ x, ϕ x ∂(ENNReal.ofReal (atomWeight μ) • Measure.dirac (zeroSeq S) +
        ENNReal.ofReal (nonAtomWeight μ) • splitOffZeroSeq μ) :=
    congrArg (fun m => ∫ x, ϕ x ∂m) hdecomp
  have hint_mix : ∫ x, ϕ x ∂μ =
      atomWeight μ * ϕ (zeroSeq S) + nonAtomWeight μ * ∫ x, ϕ x ∂(splitOffZeroSeq μ) := by
    rw [hint_eq, integral_add_measure (hϕ_int_dirac.smul_measure ENNReal.ofReal_ne_top)
        (hϕ_int_tilde.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hβ.le,
      integral_dirac' ϕ (zeroSeq S) hϕ.measurable.stronglyMeasurable, smul_eq_mul, smul_eq_mul]
  refine ⟨hprob, hmp_tilde, hzero, hdecomp, ?_⟩
  rw [hks_mix, hint_mix]
  ring

/-- Defect splitting identity `\eqref{eq:defect-splitting}`:
$\Delta_\phi(\mu) = a\bigl(P - \phi(0^\infty)\bigr) + \beta\Delta_\phi(\widetilde{\mu})$
whenever $\beta = 1 - \mu(\{0^\infty\}) > 0$. -/
theorem defect_splitting {S : Set ℕ} (P : ℝ) {ϕ : SGapSpace S → ℝ} (hϕ : Continuous ϕ)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hβ : 0 < nonAtomWeight μ) :
    freeEnergyDefect P ϕ μ =
      atomWeight μ * (P - ϕ (zeroSeq S)) +
        nonAtomWeight μ * freeEnergyDefect P ϕ (splitOffZeroSeq μ) := by
  obtain ⟨_, _, _, _, hfe⟩ := atom_splitting hμ hβ hϕ
  simp only [freeEnergyDefect_def]
  rw [hfe]
  have hab : atomWeight μ + nonAtomWeight μ = 1 := by simp [nonAtomWeight]
  calc
    P - (nonAtomWeight μ * ((kolmogorovSinaiEntropy (sGapShift S) (splitOffZeroSeq μ)).toReal +
          ∫ x, ϕ x ∂(splitOffZeroSeq μ)) + atomWeight μ * ϕ (zeroSeq S))
      = (atomWeight μ + nonAtomWeight μ) * P -
          (nonAtomWeight μ * ((kolmogorovSinaiEntropy (sGapShift S) (splitOffZeroSeq μ)).toReal +
            ∫ x, ϕ x ∂(splitOffZeroSeq μ)) + atomWeight μ * ϕ (zeroSeq S)) := by rw [hab, one_mul]
    _ = atomWeight μ * (P - ϕ (zeroSeq S)) +
          nonAtomWeight μ *
            (P - ((kolmogorovSinaiEntropy (sGapShift S) (splitOffZeroSeq μ)).toReal +
              ∫ x, ϕ x ∂(splitOffZeroSeq μ))) := by ring

/-! ### Recurrent points in $[1]$ and inverse coding $\pi^{-1}$ -/

/-- Points in $[1]$ that return to $[1]$ infinitely often (equivalently, contain infinitely
many symbols `true`). -/
@[expose] def recurrentCylinderOne (S : Set ℕ) : Set (SGapSpace S) :=
  cylinderOne S ∩ {x : SGapSpace S | ∀ N : ℕ, ∃ k ≥ N, (x : ℕ → Bool) k = true}

lemma measurableSet_recurrentCylinderOne (S : Set ℕ) :
    MeasurableSet (recurrentCylinderOne S) := by
  have hinf : {x : SGapSpace S | ∀ N : ℕ, ∃ k ≥ N, (x : ℕ → Bool) k = true} =
      ⋂ N : ℕ, ⋃ k ≥ N, (fun x : SGapSpace S => (x : ℕ → Bool) k) ⁻¹' {true} := by
    ext x
    simp [Set.mem_ofPred_eq]
  rw [recurrentCylinderOne, hinf]
  refine (measurableSet_cylinderOne S).inter (MeasurableSet.iInter fun N => ?_)
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_
  exact (measurable_pi_apply k).comp measurable_subtype_coe (measurableSet_singleton true)

lemma measure_sdiff_recurrentCylinderOne {S : Set ℕ} {μ : Measure (SGapSpace S)}
    (hμ : MeasurePreserving (sGapShift S) μ μ)
    (hzero : μ {zeroSeq S} = 0) :
    μ (cylinderOne S \ recurrentCylinderOne S) = 0 := by
  have hsub : cylinderOne S \ recurrentCylinderOne S ⊆
      ⋃ N : ℕ, (sGapShift S)^[N] ⁻¹' {zeroSeq S} := by
    intro x hx
    simp only [recurrentCylinderOne, Set.mem_sdiff, mem_inter_iff, Set.mem_ofPred_eq] at hx
    obtain ⟨hx1, hnot⟩ := hx
    push Not at hnot
    obtain ⟨N, hN⟩ := hnot hx1
    refine mem_iUnion.mpr ⟨N, mem_preimage.mpr (mem_singleton_iff.mpr ?_)⟩
    ext j
    simp only [sGapShift_iterate_apply, coe_zeroSeq]
    exact Bool.eq_false_iff.mpr fun ht =>
      hN (j + N) (Nat.le_add_left N j) (by simpa [Nat.add_comm] using ht)
  refine measure_mono_null hsub (measure_iUnion_null fun N => ?_)
  rw [(hμ.iterate N).measure_preimage (measurableSet_singleton (zeroSeq S)).nullMeasurableSet]
  exact hzero

lemma measure_recurrentCylinderOne {S : Set ℕ} {μ : Measure (SGapSpace S)}
    (hμ : MeasurePreserving (sGapShift S) μ μ)
    (hzero : μ {zeroSeq S} = 0) :
    μ (recurrentCylinderOne S) = μ (cylinderOne S) := by
  have hsub : recurrentCylinderOne S ⊆ cylinderOne S := inter_subset_left
  have hunion : recurrentCylinderOne S ∪ (cylinderOne S \ recurrentCylinderOne S) =
      cylinderOne S := Set.union_sdiff_cancel hsub
  have hdisj : Disjoint (recurrentCylinderOne S) (cylinderOne S \ recurrentCylinderOne S) :=
    disjoint_sdiff_self_right
  have hmeas : MeasurableSet (cylinderOne S \ recurrentCylinderOne S) :=
    (measurableSet_cylinderOne S).diff (measurableSet_recurrentCylinderOne S)
  rw [← hunion, measure_union hdisj hmeas, measure_sdiff_recurrentCylinderOne hμ hzero, add_zero]

lemma measure_cylinderOne_pos {S : Set ℕ} {μ : Measure (SGapSpace S)}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving (sGapShift S) μ μ)
    (hzero : μ {zeroSeq S} = 0) :
    0 < μ (cylinderOne S) ∧ 0 < μ.real (cylinderOne S) := by
  have huniv_diff : μ (Set.univ \ {zeroSeq S}) = 1 := by
    rw [measure_sdiff_null hzero, measure_univ]
  have hpos : 0 < μ (cylinderOne S) := by
    by_contra hle
    have h0 : μ (cylinderOne S) = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hunion : μ (⋃ j : ℕ, (sGapShift S)^[j] ⁻¹' cylinderOne S) = 0 := by
      refine measure_iUnion_null fun j => ?_
      rw [(hμ.iterate j).measure_preimage (measurableSet_cylinderOne S).nullMeasurableSet, h0]
    rw [iUnion_preimage_cylinderOne, huniv_diff] at hunion
    exact one_ne_zero hunion
  refine ⟨hpos, ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)⟩

/-- Position of the `n`-th occurrence of `true` (`1`) in a recurrent point `x ∈ [1]`. -/
def onePos {S : Set ℕ} {x : SGapSpace S} (hx : x ∈ recurrentCylinderOne S) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.find (hx.2 (onePos hx n + 1))

private lemma onePos_zero {S : Set ℕ} {x : SGapSpace S} (hx : x ∈ recurrentCylinderOne S) :
    onePos hx 0 = 0 := rfl

private lemma onePos_lt_succ {S : Set ℕ} {x : SGapSpace S} (hx : x ∈ recurrentCylinderOne S)
    (n : ℕ) : onePos hx n < onePos hx (n + 1) := by
  have h := (Nat.find_spec (hx.2 (onePos hx n + 1))).1
  simp only [onePos]; omega

private lemma onePos_strictMono {S : Set ℕ} {x : SGapSpace S} (hx : x ∈ recurrentCylinderOne S) :
    StrictMono (onePos hx) :=
  strictMono_nat_of_lt_succ (onePos_lt_succ hx)

private lemma coe_onePos {S : Set ℕ} {x : SGapSpace S} (hx : x ∈ recurrentCylinderOne S) :
    ∀ n : ℕ, (x : ℕ → Bool) (onePos hx n) = true
  | 0 => hx.1
  | n + 1 => (Nat.find_spec (hx.2 (onePos hx n + 1))).2

private lemma coe_eq_false_between_onePos {S : Set ℕ} {x : SGapSpace S}
    (hx : x ∈ recurrentCylinderOne S) {n k : ℕ}
    (hk1 : onePos hx n < k) (hk2 : k < onePos hx (n + 1)) :
    (x : ℕ → Bool) k = false := by
  rw [Bool.eq_false_iff]
  intro ht
  exact Nat.find_min (hx.2 (onePos hx n + 1)) hk2 ⟨by omega, ht⟩

lemma onePos_gap_mem {S : Set ℕ} {x : SGapSpace S} (hx : x ∈ recurrentCylinderOne S)
    (n : ℕ) : onePos hx (n + 1) - onePos hx n - 1 ∈ S :=
  x.2 (onePos hx n) (onePos hx (n + 1)) (onePos_lt_succ hx n)
    (coe_onePos hx n) (coe_onePos hx (n + 1))
    (fun _ hk1 hk2 => coe_eq_false_between_onePos hx hk1 hk2)

lemma renewalEncode_mem_recurrentCylinderOne (S : Set ℕ) (y : RenewalSpace S) :
    renewalEncode S y ∈ recurrentCylinderOne S := by
  refine ⟨renewalEncode_mem_cylinderOne S y, fun N => ?_⟩
  refine ⟨renewalBlockStart S y N, le_renewalBlockStart S y N, ?_⟩
  exact renewalEncodeSeq_eq_true_iff.mpr ⟨N, rfl⟩

private lemma onePos_renewalEncode {S : Set ℕ} (y : RenewalSpace S) :
    ∀ n : ℕ, onePos (renewalEncode_mem_recurrentCylinderOne S y) n = renewalBlockStart S y n
  | 0 => rfl
  | n + 1 => by
    let hy := renewalEncode_mem_recurrentCylinderOne S y
    have ih := onePos_renewalEncode y n
    have hge : onePos hy n + 1 ≤ renewalBlockStart S y (n + 1) := by
      rw [ih, renewalBlockStart_succ]; omega
    have htrue : (renewalEncode S y : ℕ → Bool) (renewalBlockStart S y (n + 1)) = true :=
      renewalEncodeSeq_eq_true_iff.mpr ⟨n + 1, rfl⟩
    change Nat.find (hy.2 (onePos hy n + 1)) = renewalBlockStart S y (n + 1)
    refine le_antisymm (Nat.find_min' _ ⟨hge, htrue⟩) ?_
    by_contra hlt
    push Not at hlt
    have hspec := Nat.find_spec (hy.2 (onePos hy n + 1))
    obtain ⟨m, hm⟩ := renewalEncodeSeq_eq_true_iff.mp hspec.2
    have h1 : n < m := (renewalBlockStart_strictMono S y).lt_iff_lt.mp (by omega)
    have h2 : m < n + 1 := (renewalBlockStart_strictMono S y).lt_iff_lt.mp (by omega)
    omega

/-- Inverse coding map $\pi^{-1} : X_S \to Y_S$ on recurrent points of $[1]$ (extended by a
fixed basepoint outside `recurrentCylinderOne S`). -/
@[expose] def renewalDecode (S : Set ℕ) (hS : S.Nonempty) (x : SGapSpace S) : RenewalSpace S :=
  fun n =>
    @dite _ (x ∈ recurrentCylinderOne S) (Classical.propDecidable _)
      (fun hx => ⟨onePos hx (n + 1) - onePos hx n - 1, onePos_gap_mem hx n⟩)
      (fun _ => ⟨hS.some, hS.some_mem⟩)

lemma renewalDecode_renewalEncode {S : Set ℕ} (hS : S.Nonempty) (y : RenewalSpace S) :
    renewalDecode S hS (renewalEncode S y) = y := by
  ext n
  have hy := renewalEncode_mem_recurrentCylinderOne S y
  simp only [renewalDecode, dite_eq_left hy, onePos_renewalEncode, renewalBlockStart_succ]
  omega

lemma renewalEncode_renewalDecode {S : Set ℕ} (hS : S.Nonempty) {x : SGapSpace S}
    (hx : x ∈ recurrentCylinderOne S) :
    renewalEncode S (renewalDecode S hS x) = x := by
  have hbs : ∀ n : ℕ, renewalBlockStart S (renewalDecode S hS x) n = onePos hx n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [renewalBlockStart_succ, ih]
      simp only [renewalDecode, dite_eq_left hx]
      have hlt := onePos_lt_succ hx n
      omega
  ext k
  rw [coe_renewalEncode, Bool.eq_iff_iff, renewalEncodeSeq_eq_true_iff]
  constructor
  · rintro ⟨n, rfl⟩
    rw [hbs n]
    exact coe_onePos hx n
  · intro hk
    have hex : ∃ n : ℕ, k ≤ onePos hx n :=
      ⟨k, le_trans (Nat.le_refl k) ((onePos_strictMono hx).id_le k)⟩
    have hle : k ≤ onePos hx (Nat.find hex) := Nat.find_spec hex
    rcases lt_or_eq_of_le hle with hlt | heq
    · generalize hn_def : Nat.find hex = n at hle hlt
      rcases n with _ | n
      · rw [onePos_zero] at hlt; omega
      · have hgt : onePos hx n < k := by
          by_contra hle'
          push Not at hle'
          have hmin := Nat.find_min hex (m := n) (by omega)
          exact hmin hle'
        have hfalse := coe_eq_false_between_onePos hx hgt hlt
        rw [hk] at hfalse; cases hfalse
    · exact ⟨Nat.find hex, by rw [hbs]; exact heq.symm⟩

lemma returnTime_renewalDecode {S : Set ℕ} (hS : S.Nonempty) {x : SGapSpace S}
    (hx : x ∈ recurrentCylinderOne S) :
    returnTime S (renewalDecode S hS x) = onePos hx 1 := by
  rw [returnTime_def]
  simp only [renewalDecode, dite_eq_left hx]
  have hlt : 0 < onePos hx 1 := by simpa [onePos_zero] using onePos_lt_succ hx 0
  change onePos hx 1 - onePos hx 0 - 1 + 1 = onePos hx 1
  rw [onePos_zero]
  omega

lemma sGapShift_returnTime_of_mem_recurrentCylinderOne {S : Set ℕ} (hS : S.Nonempty)
    {x : SGapSpace S} (hx : x ∈ recurrentCylinderOne S) :
    (sGapShift S)^[returnTime S (renewalDecode S hS x)] x ∈ recurrentCylinderOne S := by
  have henc := renewalEncode_renewalDecode hS hx
  have h1 : (sGapShift S)^[returnTime S (renewalDecode S hS x)] x =
      (sGapShift S)^[returnTime S (renewalDecode S hS x)]
        (renewalEncode S (renewalDecode S hS x)) := by
    rw [henc]
  rw [h1, sGapShift_returnTime_renewalEncode]
  exact renewalEncode_mem_recurrentCylinderOne S _

lemma renewalDecode_sGapShift_returnTime {S : Set ℕ} (hS : S.Nonempty) {x : SGapSpace S}
    (hx : x ∈ recurrentCylinderOne S) :
    renewalDecode S hS ((sGapShift S)^[returnTime S (renewalDecode S hS x)] x) =
      renewalShift S (renewalDecode S hS x) := by
  have henc := renewalEncode_renewalDecode hS hx
  have h1 : (sGapShift S)^[returnTime S (renewalDecode S hS x)] x =
      (sGapShift S)^[returnTime S (renewalDecode S hS x)]
        (renewalEncode S (renewalDecode S hS x)) := by
    rw [henc]
  rw [h1, sGapShift_returnTime_renewalEncode, renewalDecode_renewalEncode]

private lemma measurableSet_onePos_eq (S : Set ℕ) :
    ∀ k m : ℕ, MeasurableSet {x : SGapSpace S | ∃ hx : x ∈ recurrentCylinderOne S, onePos hx k = m}
  | 0, m => by
    by_cases hm : m = 0
    · subst hm
      have heq : {x : SGapSpace S | ∃ hx : x ∈ recurrentCylinderOne S, onePos hx 0 = 0} =
          recurrentCylinderOne S := by
        ext x; simp [onePos_zero]
      rw [heq]; exact measurableSet_recurrentCylinderOne S
    · have heq : {x : SGapSpace S | ∃ hx : x ∈ recurrentCylinderOne S, onePos hx 0 = m} = ∅ := by
        ext x; simp [onePos_zero, Ne.symm hm]
      rw [heq]; exact MeasurableSet.empty
  | k + 1, m => by
    have heq : {x : SGapSpace S | ∃ hx : x ∈ recurrentCylinderOne S, onePos hx (k + 1) = m} =
        ⋃ a ∈ Finset.range m,
          ({x : SGapSpace S | ∃ hx : x ∈ recurrentCylinderOne S, onePos hx k = a} ∩
            ((fun x : SGapSpace S => (x : ℕ → Bool) m) ⁻¹' {true}) ∩
            ⋂ j ∈ Finset.Ioo a m, ((fun x : SGapSpace S => (x : ℕ → Bool) j) ⁻¹' {false})) := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_inter_iff, mem_preimage,
        mem_singleton_iff, mem_iInter₂]
      constructor
      · rintro ⟨hx, rfl⟩
        refine ⟨onePos hx k, onePos_lt_succ hx k, ⟨⟨hx, rfl⟩, coe_onePos hx (k + 1)⟩, ?_⟩
        intro j hj
        rw [Finset.mem_Ioo] at hj
        exact coe_eq_false_between_onePos hx hj.1 hj.2
      · rintro ⟨a, ham, ⟨⟨hx, ha⟩, hm_true⟩, hmid⟩
        refine ⟨hx, le_antisymm ?_ ?_⟩
        · exact Nat.find_min' (hx.2 (onePos hx k + 1)) ⟨by omega, hm_true⟩
        · by_contra hlt
          push Not at hlt
          have hspec := Nat.find_spec (hx.2 (onePos hx k + 1))
          have hmem : Nat.find (hx.2 (onePos hx k + 1)) ∈ Finset.Ioo a m :=
            Finset.mem_Ioo.mpr ⟨by omega, hlt⟩
          have hfalse := hmid _ hmem
          rw [hspec.2] at hfalse; cases hfalse
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun a _ => ?_
    refine ((measurableSet_onePos_eq S k a).inter ?_).inter ?_
    · exact (measurable_pi_apply m).comp measurable_subtype_coe (measurableSet_singleton true)
    · refine Finset.measurableSet_biInter _ fun j _ => ?_
      exact (measurable_pi_apply j).comp measurable_subtype_coe (measurableSet_singleton false)

theorem measurable_renewalDecode (S : Set ℕ) (hS : S.Nonempty) :
    Measurable (renewalDecode S hS) := by
  refine Measurable.of_eval fun n => ?_
  refine measurable_to_countable' fun s => ?_
  by_cases hs : s = ⟨hS.some, hS.some_mem⟩
  · subst hs
    have heq : (fun x => renewalDecode S hS x n) ⁻¹' {⟨hS.some, hS.some_mem⟩} =
        (recurrentCylinderOne S)ᶜ ∪
          ⋃ a : ℕ, ({x : SGapSpace S | ∃ hx : x ∈ recurrentCylinderOne S, onePos hx n = a} ∩
            {x : SGapSpace S | ∃ hx : x ∈ recurrentCylinderOne S,
              onePos hx (n + 1) = a + hS.some + 1}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, renewalDecode, mem_union, mem_compl_iff,
        mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hx : x ∈ recurrentCylinderOne S
      · rw [dite_eq_left hx]
        have hnot : x ∉ recurrentCylinderOne S ↔ False := iff_false_intro (not_not.mpr hx)
        rw [hnot]
        simp only [false_or, Subtype.mk.injEq]
        constructor
        · intro h
          have hlt := onePos_lt_succ hx n
          refine ⟨onePos hx n, ⟨hx, rfl⟩, hx, ?_⟩
          omega
        · rintro ⟨a, ⟨_, ha⟩, ⟨_, ha1⟩⟩
          omega
      · rw [dite_eq_right hx]
        simp [hx]
    rw [heq]
    refine (measurableSet_recurrentCylinderOne S).compl.union (MeasurableSet.iUnion fun a => ?_)
    exact (measurableSet_onePos_eq S n a).inter
      (measurableSet_onePos_eq S (n + 1) (a + hS.some + 1))
  · have heq : (fun x => renewalDecode S hS x n) ⁻¹' {s} =
        ⋃ a : ℕ, ({x : SGapSpace S | ∃ hx : x ∈ recurrentCylinderOne S, onePos hx n = a} ∩
          {x : SGapSpace S | ∃ hx : x ∈ recurrentCylinderOne S,
            onePos hx (n + 1) = a + (s : ℕ) + 1}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, renewalDecode, mem_iUnion, mem_inter_iff,
        Set.mem_ofPred_eq]
      by_cases hx : x ∈ recurrentCylinderOne S
      · rw [dite_eq_left hx]
        simp only [Subtype.ext_iff]
        constructor
        · intro h
          have hlt := onePos_lt_succ hx n
          refine ⟨onePos hx n, ⟨hx, rfl⟩, hx, ?_⟩
          omega
        · rintro ⟨a, ⟨_, ha⟩, ⟨_, ha1⟩⟩
          omega
      · rw [dite_eq_right hx]
        simp [hx, Ne.symm hs]
    rw [heq]
    refine MeasurableSet.iUnion fun a => ?_
    exact (measurableSet_onePos_eq S n a).inter
      (measurableSet_onePos_eq S (n + 1) (a + (s : ℕ) + 1))

/-! ### Induced measure on $Y_S$, Kac's formula, and tower recovery -/

/-- The induced measure $\nu = \pi_*^{-1}(\mu|_{[1]} / \mu([1]))$ on $Y_S$. -/
@[expose] def inducedMeasure {S : Set ℕ} (hS : S.Nonempty)
    (μ : Measure (SGapSpace S)) : Measure (RenewalSpace S) :=
  ((μ (cylinderOne S))⁻¹ • μ.restrict (cylinderOne S)).map (renewalDecode S hS)

lemma isProbabilityMeasure_inducedMeasure {S : Set ℕ} (hS : S.Nonempty)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0) :
    IsProbabilityMeasure (inducedMeasure hS μ) := by
  have ⟨hpos, _⟩ := measure_cylinderOne_pos hμ hzero
  have htop : μ (cylinderOne S) ≠ ⊤ := measure_ne_top μ _
  refine ⟨?_⟩
  rw [inducedMeasure, Measure.map_apply (measurable_renewalDecode S hS) MeasurableSet.univ,
    preimage_univ, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' htop]

private def zeroPrefixSet (S : Set ℕ) (k : ℕ) : Set (SGapSpace S) :=
  {x | ∀ i ≤ k, (x : ℕ → Bool) i = false}

private def oneZeroPrefixSet (S : Set ℕ) (n : ℕ) : Set (SGapSpace S) :=
  {x | (x : ℕ → Bool) 0 = true ∧ ∀ i, 1 ≤ i → i ≤ n → (x : ℕ → Bool) i = false}

private def firstReturnCell (S : Set ℕ) (n : ℕ) : Set (SGapSpace S) :=
  oneZeroPrefixSet S n \ oneZeroPrefixSet S (n + 1)

private lemma measurableSet_zeroPrefixSet (S : Set ℕ) (k : ℕ) :
    MeasurableSet (zeroPrefixSet S k) := by
  have heq : zeroPrefixSet S k =
      ⋂ i ∈ Finset.range (k + 1), (fun x : SGapSpace S => (x : ℕ → Bool) i) ⁻¹' {false} := by
    ext x; simp [zeroPrefixSet, Set.mem_ofPred_eq]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun i _ =>
    (measurable_pi_apply i).comp measurable_subtype_coe (measurableSet_singleton false)

private lemma measurableSet_oneZeroPrefixSet (S : Set ℕ) (n : ℕ) :
    MeasurableSet (oneZeroPrefixSet S n) := by
  have heq : oneZeroPrefixSet S n =
      cylinderOne S ∩
        ⋂ i ∈ Finset.Icc 1 n, (fun x : SGapSpace S => (x : ℕ → Bool) i) ⁻¹' {false} := by
    ext x; simp [oneZeroPrefixSet, mem_cylinderOne_iff, Set.mem_ofPred_eq]
  rw [heq]
  refine (measurableSet_cylinderOne S).inter (Finset.measurableSet_biInter _ fun i _ => ?_)
  exact (measurable_pi_apply i).comp measurable_subtype_coe (measurableSet_singleton false)

private lemma measurableSet_firstReturnCell (S : Set ℕ) (n : ℕ) :
    MeasurableSet (firstReturnCell S n) :=
  (measurableSet_oneZeroPrefixSet S n).diff (measurableSet_oneZeroPrefixSet S (n + 1))

private lemma oneZeroPrefixSet_zero (S : Set ℕ) :
    oneZeroPrefixSet S 0 = cylinderOne S := by
  ext x; simp [oneZeroPrefixSet, mem_cylinderOne_iff, Set.mem_ofPred_eq]; omega

private lemma oneZeroPrefixSet_antitone (S : Set ℕ) : Antitone (oneZeroPrefixSet S) :=
  antitone_nat_of_succ_le fun _ _ hx => ⟨hx.1, fun i hi1 hin => hx.2 i hi1 (Nat.le_succ_of_le hin)⟩

private lemma zeroPrefixSet_antitone (S : Set ℕ) : Antitone (zeroPrefixSet S) :=
  antitone_nat_of_succ_le fun _ _ hx i hik => hx i (Nat.le_succ_of_le hik)

private lemma iInter_zeroPrefixSet (S : Set ℕ) :
    (⋂ k : ℕ, zeroPrefixSet S k) = {zeroSeq S} := by
  ext x
  simp only [mem_iInter, zeroPrefixSet, Set.mem_ofPred_eq, mem_singleton_iff, Subtype.ext_iff,
    funext_iff, coe_zeroSeq]
  exact ⟨fun h i => h i i le_rfl, fun h k i _ => h i⟩

private lemma iInter_oneZeroPrefixSet_subset (S : Set ℕ) :
    (⋂ n : ℕ, oneZeroPrefixSet S n) ⊆ (sGapShift S) ⁻¹' {zeroSeq S} := by
  intro x hx
  simp only [mem_iInter, oneZeroPrefixSet, Set.mem_ofPred_eq] at hx
  ext i
  simp only [sGapShift_apply, coe_zeroSeq]
  exact (hx (i + 1)).2 (i + 1) (Nat.succ_pos i) le_rfl

private lemma mem_firstReturnCell_iff_returnTime {S : Set ℕ} (hS : S.Nonempty)
    {x : SGapSpace S} (hx : x ∈ recurrentCylinderOne S) (n : ℕ) :
    x ∈ firstReturnCell S n ↔ returnTime S (renewalDecode S hS x) = n + 1 := by
  rw [returnTime_renewalDecode hS hx, firstReturnCell, Set.mem_sdiff]
  simp only [oneZeroPrefixSet, Set.mem_ofPred_eq, not_and, not_forall]
  constructor
  · rintro ⟨⟨_, hzeros⟩, hnot⟩
    obtain ⟨i, hi1, hin1, hne⟩ := hnot hx.1
    have htrue : (x : ℕ → Bool) i = true := Bool.eq_true_of_not_eq_false hne
    have hin : i = n + 1 := by
      by_contra hne'
      have hfalse := hzeros i hi1 (by omega)
      rw [htrue] at hfalse; cases hfalse
    subst hin
    refine le_antisymm (Nat.find_min' (hx.2 (onePos hx 0 + 1)) ⟨by simp [onePos_zero], htrue⟩) ?_
    by_contra hlt
    push Not at hlt
    have hlt' : Nat.find (hx.2 (onePos hx 0 + 1)) < n + 1 := hlt
    have hspec := Nat.find_spec (hx.2 (onePos hx 0 + 1))
    have hpos1 : 1 ≤ Nat.find (hx.2 (onePos hx 0 + 1)) := by
      have := hspec.1; rw [onePos_zero] at this; omega
    have hfalse := hzeros _ hpos1 (by omega)
    rw [hspec.2] at hfalse; cases hfalse
  · intro h1
    refine ⟨⟨hx.1, fun i hi1 hin => ?_⟩, fun _ => ?_⟩
    · refine coe_eq_false_between_onePos hx (n := 0) (by rw [onePos_zero]; omega) ?_
      change i < onePos hx 1
      omega
    · have ht1 : (x : ℕ → Bool) (onePos hx 1) = true := coe_onePos hx 1
      rw [h1] at ht1
      exact ⟨n + 1, Nat.succ_pos n, le_rfl, by simp [ht1]⟩

private lemma disjoint_oneZeroPrefixSet_inter_zeroPrefixSet (S : Set ℕ) (n : ℕ)
    (B₁ B₂ : Set (SGapSpace S)) :
    Disjoint (oneZeroPrefixSet S n ∩ B₁) (zeroPrefixSet S n ∩ B₂) := by
  rw [disjoint_left]
  intro x hx1 hx2
  have ht : (x : ℕ → Bool) 0 = true := hx1.1.1
  have hf : (x : ℕ → Bool) 0 = false := hx2.1 0 (Nat.zero_le _)
  rw [ht] at hf; cases hf

private lemma measure_oneZeroPrefixSet_succ {S : Set ℕ} {μ : Measure (SGapSpace S)}
    (hμ : MeasurePreserving (sGapShift S) μ μ)
    (n j : ℕ) {A : Set (SGapSpace S)} (hA : MeasurableSet A) :
    μ (oneZeroPrefixSet S (n + 1) ∩ (sGapShift S)^[j + 1] ⁻¹' A) +
      μ (zeroPrefixSet S (n + 1) ∩ (sGapShift S)^[j + 1] ⁻¹' A) =
    μ (zeroPrefixSet S n ∩ (sGapShift S)^[j] ⁻¹' A) := by
  have hunion : (oneZeroPrefixSet S (n + 1) ∩ (sGapShift S)^[j + 1] ⁻¹' A) ∪
      (zeroPrefixSet S (n + 1) ∩ (sGapShift S)^[j + 1] ⁻¹' A) =
      (sGapShift S) ⁻¹' (zeroPrefixSet S n ∩ (sGapShift S)^[j] ⁻¹' A) := by
    ext x
    simp only [mem_union, mem_inter_iff, oneZeroPrefixSet, zeroPrefixSet, Set.mem_ofPred_eq,
      mem_preimage, sGapShift_apply]
    constructor
    · rintro (⟨⟨_, h1⟩, hA'⟩ | ⟨h0, hA'⟩)
      · exact ⟨fun i hik => h1 (i + 1) (Nat.succ_pos i) (Nat.succ_le_succ hik),
          by simpa [Function.iterate_succ_apply] using hA'⟩
      · exact ⟨fun i hik => h0 (i + 1) (Nat.succ_le_succ hik),
          by simpa [Function.iterate_succ_apply] using hA'⟩
    · rintro ⟨h0, hA'⟩
      have hA'' : (sGapShift S)^[j + 1] x ∈ A := by
        simpa [Function.iterate_succ_apply] using hA'
      cases hx0 : (x : ℕ → Bool) 0
      · refine Or.inr ⟨fun i hik => ?_, hA''⟩
        rcases i with _ | i
        · exact hx0
        · exact h0 i (Nat.le_of_succ_le_succ hik)
      · refine Or.inl ⟨⟨rfl, fun i hi1 hin1 => ?_⟩, hA''⟩
        rcases i with _ | i
        · omega
        · exact h0 i (Nat.le_of_succ_le_succ hin1)
  have hdisj := disjoint_oneZeroPrefixSet_inter_zeroPrefixSet S (n + 1)
    ((sGapShift S)^[j + 1] ⁻¹' A) ((sGapShift S)^[j + 1] ⁻¹' A)
  have hm1 : MeasurableSet (oneZeroPrefixSet S (n + 1) ∩ (sGapShift S)^[j + 1] ⁻¹' A) :=
    (measurableSet_oneZeroPrefixSet S (n + 1)).inter ((measurable_sGapShift S).iterate (j + 1) hA)
  have hm2 : MeasurableSet (zeroPrefixSet S (n + 1) ∩ (sGapShift S)^[j + 1] ⁻¹' A) :=
    (measurableSet_zeroPrefixSet S (n + 1)).inter ((measurable_sGapShift S).iterate (j + 1) hA)
  rw [← measure_union hdisj hm2, hunion,
    hμ.measure_preimage ((measurableSet_zeroPrefixSet S n).inter
      ((measurable_sGapShift S).iterate j hA)).nullMeasurableSet]

private lemma tsum_firstReturnCell_measure {S : Set ℕ} {μ : Measure (SGapSpace S)}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving (sGapShift S) μ μ)
    (hzero : μ {zeroSeq S} = 0) (j : ℕ) {A : Set (SGapSpace S)} (hA : MeasurableSet A) :
    (∑' k : ℕ, μ (firstReturnCell S (j + k) ∩ (sGapShift S)^[j] ⁻¹' A)) =
      μ (oneZeroPrefixSet S j ∩ (sGapShift S)^[j] ⁻¹' A) := by
  let B := (sGapShift S)^[j] ⁻¹' A
  have hB : MeasurableSet B := (measurable_sGapShift S).iterate j hA
  have hterm : ∀ k : ℕ,
      μ (firstReturnCell S (j + k) ∩ B) + μ (oneZeroPrefixSet S (j + (k + 1)) ∩ B) =
        μ (oneZeroPrefixSet S (j + k) ∩ B) := by
    intro k
    have hsub : oneZeroPrefixSet S (j + (k + 1)) ∩ B ⊆ oneZeroPrefixSet S (j + k) ∩ B :=
      inter_subset_inter_left B (oneZeroPrefixSet_antitone S (by omega))
    have hdiff : (oneZeroPrefixSet S (j + k) ∩ B) \ (oneZeroPrefixSet S (j + (k + 1)) ∩ B) =
        firstReturnCell S (j + k) ∩ B := by
      ext x; simp [firstReturnCell, Nat.add_assoc]; tauto
    rw [← hdiff, measure_sdiff hsub
      ((measurableSet_oneZeroPrefixSet S (j + (k + 1))).inter hB).nullMeasurableSet
      (measure_ne_top μ _),
      tsub_add_cancel_of_le (measure_mono hsub)]
  have hpartial : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, μ (firstReturnCell S (j + k) ∩ B)) +
        μ (oneZeroPrefixSet S (j + N) ∩ B) =
      μ (oneZeroPrefixSet S j ∩ B) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, hterm N, ih]
  have htend_tail : Tendsto (fun N : ℕ => μ (oneZeroPrefixSet S (j + N) ∩ B)) atTop (nhds 0) := by
    have hanti : Antitone (fun N : ℕ => oneZeroPrefixSet S (j + N)) := fun m n hmn =>
      oneZeroPrefixSet_antitone S (Nat.add_le_add_left hmn j)
    have ht := tendsto_measure_iInter_atTop
      (fun N => (measurableSet_oneZeroPrefixSet S (j + N)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ _⟩
    have hnull : μ (⋂ N : ℕ, oneZeroPrefixSet S (j + N)) = 0 := by
      refine measure_mono_null (fun x hx => iInter_oneZeroPrefixSet_subset S ?_) ?_
      · rw [mem_iInter] at hx ⊢
        intro n
        exact oneZeroPrefixSet_antitone S (Nat.le_add_left n j) (hx n)
      · rw [hμ.measure_preimage (measurableSet_singleton (zeroSeq S)).nullMeasurableSet]
        exact hzero
    rw [hnull] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun N => measure_mono inter_subset_left)
  have hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, μ (firstReturnCell S (j + k) ∩ B))
      atTop (nhds (μ (oneZeroPrefixSet S j ∩ B))) := by
    have hlim_sum : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, μ (firstReturnCell S (j + k) ∩ B)) +
          μ (oneZeroPrefixSet S (j + N) ∩ B)) atTop (nhds (μ (oneZeroPrefixSet S j ∩ B))) := by
      simp_rw [hpartial]
      exact tendsto_const_nhds
    simpa using ENNReal.Tendsto.sub hlim_sum htend_tail (Or.inl (measure_ne_top μ _))
  have hmono : Monotone (fun N : ℕ => ∑ k ∈ Finset.range N, μ (firstReturnCell S (j + k) ∩ B)) :=
    fun m n hmn => Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
  rw [ENNReal.tsum_eq_iSup_nat]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim

private lemma tsum_oneZeroPrefixSet_measure {S : Set ℕ} {μ : Measure (SGapSpace S)}
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving (sGapShift S) μ μ)
    (hzero : μ {zeroSeq S} = 0) {A : Set (SGapSpace S)} (hA : MeasurableSet A) :
    (∑' j : ℕ, μ (oneZeroPrefixSet S j ∩ (sGapShift S)^[j] ⁻¹' A)) = μ A := by
  have hstep : ∀ j : ℕ,
      μ (oneZeroPrefixSet S (j + 1) ∩ (sGapShift S)^[j + 1] ⁻¹' A) +
        μ (zeroPrefixSet S (j + 1) ∩ (sGapShift S)^[j + 1] ⁻¹' A) =
      μ (zeroPrefixSet S j ∩ (sGapShift S)^[j] ⁻¹' A) :=
    fun j => measure_oneZeroPrefixSet_succ hμ j j hA
  have hbase : μ (oneZeroPrefixSet S 0 ∩ A) + μ (zeroPrefixSet S 0 ∩ A) = μ A := by
    have hunion : (oneZeroPrefixSet S 0 ∩ A) ∪ (zeroPrefixSet S 0 ∩ A) = A := by
      ext x
      simp only [mem_union, mem_inter_iff, oneZeroPrefixSet_zero, mem_cylinderOne_iff,
        zeroPrefixSet, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨_, hA'⟩ | ⟨_, hA'⟩) <;> exact hA'
      · intro hA'
        cases hx0 : (x : ℕ → Bool) 0
        · refine Or.inr ⟨fun i hi => ?_, hA'⟩
          have : i = 0 := by omega
          subst this; exact hx0
        · exact Or.inl ⟨rfl, hA'⟩
    have hdisj := disjoint_oneZeroPrefixSet_inter_zeroPrefixSet S 0 A A
    rw [← measure_union hdisj ((measurableSet_zeroPrefixSet S 0).inter hA), hunion]
  have hpartial : ∀ N : ℕ,
      (∑ j ∈ Finset.range (N + 1), μ (oneZeroPrefixSet S j ∩ (sGapShift S)^[j] ⁻¹' A)) +
        μ (zeroPrefixSet S N ∩ (sGapShift S)^[N] ⁻¹' A) = μ A := by
    intro N
    induction N with
    | zero => simpa using hbase
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, hstep N, ih]
  have htend_tail : Tendsto (fun N : ℕ => μ (zeroPrefixSet S N ∩ (sGapShift S)^[N] ⁻¹' A))
      atTop (nhds 0) := by
    have ht := tendsto_measure_iInter_atTop
      (fun N => (measurableSet_zeroPrefixSet S N).nullMeasurableSet) (zeroPrefixSet_antitone S)
      ⟨0, measure_ne_top μ _⟩
    rw [iInter_zeroPrefixSet, hzero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun N => measure_mono inter_subset_left)
  have hlim : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range (N + 1), μ (oneZeroPrefixSet S j ∩ (sGapShift S)^[j] ⁻¹' A))
      atTop (nhds (μ A)) := by
    have hlim_sum : Tendsto (fun N : ℕ =>
        (∑ j ∈ Finset.range (N + 1), μ (oneZeroPrefixSet S j ∩ (sGapShift S)^[j] ⁻¹' A)) +
          μ (zeroPrefixSet S N ∩ (sGapShift S)^[N] ⁻¹' A)) atTop (nhds (μ A)) := by
      simp_rw [hpartial]
      exact tendsto_const_nhds
    simpa using ENNReal.Tendsto.sub hlim_sum htend_tail (Or.inl (measure_ne_top μ _))
  have hlim_shift : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range N, μ (oneZeroPrefixSet S j ∩ (sGapShift S)^[j] ⁻¹' A))
      atTop (nhds (μ A)) :=
    (tendsto_add_atTop_iff_nat 1).mp hlim
  have hmono : Monotone (fun N : ℕ =>
      ∑ j ∈ Finset.range N, μ (oneZeroPrefixSet S j ∩ (sGapShift S)^[j] ⁻¹' A)) :=
    fun m n hmn => Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
  rw [ENNReal.tsum_eq_iSup_nat]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim_shift

private lemma lintegral_towerKernel_inducedMeasure {S : Set ℕ} (hS : S.Nonempty)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0)
    {A : Set (SGapSpace S)} (hA : MeasurableSet A) :
    (∫⁻ y, towerKernel y A ∂(inducedMeasure hS μ)) = (μ (cylinderOne S))⁻¹ * μ A := by
  have hmeas_tk : Measurable (fun y : RenewalSpace S => towerKernel y A) :=
    (Measure.measurable_coe hA).comp (measurable_towerKernel S)
  rw [inducedMeasure, lintegral_map hmeas_tk (measurable_renewalDecode S hS),
    lintegral_smul_measure, smul_eq_mul]
  congr 1
  have hae :
      (fun x : SGapSpace S => towerKernel (renewalDecode S hS x) A) =ᵐ[μ.restrict (cylinderOne S)]
      fun x : SGapSpace S =>
        ∑' n : ℕ, (firstReturnCell S n).indicator
          (fun z => ∑ j ∈ Finset.range (n + 1),
            A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j] z)) x := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_cylinderOne S)]
    have hnull : μ (cylinderOne S \ recurrentCylinderOne S) = 0 :=
      measure_sdiff_recurrentCylinderOne hμ hzero
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx_not_diff hx_cyl
    have hx : x ∈ recurrentCylinderOne S := by
      by_contra hnot
      exact hx_not_diff ⟨hx_cyl, hnot⟩
    rw [towerKernel_apply S _ hA, renewalEncode_renewalDecode hS hx]
    let r := returnTime S (renewalDecode S hS x)
    have hr1 : 1 ≤ r := one_le_returnTime S _
    have hcell : x ∈ firstReturnCell S (r - 1) := by
      rw [mem_firstReturnCell_iff_returnTime hS hx]
      exact (Nat.sub_add_cancel hr1).symm
    rw [tsum_eq_single (r - 1)]
    · rw [indicator_of_mem hcell, Nat.sub_add_cancel hr1]
      rfl
    · intro n hn
      rw [indicator_of_notMem]
      intro hmem
      rw [mem_firstReturnCell_iff_returnTime hS hx] at hmem
      exact hn (by omega)
  rw [lintegral_congr_ae hae, lintegral_tsum]
  · simp_rw [lintegral_indicator (measurableSet_firstReturnCell S _)]
    have hpiece : ∀ n : ℕ,
        (∫⁻ z in firstReturnCell S n,
          ∑ j ∈ Finset.range (n + 1),
            A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j] z) ∂(μ.restrict (cylinderOne S))) =
        ∑ j ∈ Finset.range (n + 1),
          μ (firstReturnCell S n ∩ (sGapShift S)^[j] ⁻¹' A) := by
      intro n
      have hsum_int : ∀ s : Finset ℕ,
          (∫⁻ z in firstReturnCell S n,
            ∑ j ∈ s, A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[j] z)
              ∂(μ.restrict (cylinderOne S))) =
          ∑ j ∈ s, μ (firstReturnCell S n ∩ (sGapShift S)^[j] ⁻¹' A) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left
            (f := fun z => A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[a] z))
            ((measurable_const.indicator hA).comp ((measurable_sGapShift S).iterate a)), ih]
          congr 1
          rw [Measure.restrict_restrict (measurableSet_firstReturnCell S n)]
          have hsub : firstReturnCell S n ⊆ cylinderOne S :=
            Set.sdiff_subset.trans
              (by rw [← oneZeroPrefixSet_zero]; exact oneZeroPrefixSet_antitone S (Nat.zero_le n))
          have hind : (fun z => A.indicator (fun _ => (1 : ℝ≥0∞)) ((sGapShift S)^[a] z)) =
              ((sGapShift S)^[a] ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext z; rfl
          rw [inter_eq_left.mpr hsub, hind,
            lintegral_indicator_const ((measurable_sGapShift S).iterate a hA),
            one_mul, Measure.restrict_apply ((measurable_sGapShift S).iterate a hA), inter_comm]
      exact hsum_int (Finset.range (n + 1))
    simp_rw [hpiece]
    have hdouble :
        (∑' n : ℕ, ∑ j ∈ Finset.range (n + 1),
          μ (firstReturnCell S n ∩ (sGapShift S)^[j] ⁻¹' A)) =
        ∑' j : ℕ, ∑' k : ℕ,
          μ (firstReturnCell S (j + k) ∩ (sGapShift S)^[j] ⁻¹' A) := by
      have hrewrite : ∀ n : ℕ,
          (∑ j ∈ Finset.range (n + 1), μ (firstReturnCell S n ∩ (sGapShift S)^[j] ⁻¹' A)) =
            ∑' j : ℕ, if j ≤ n then μ (firstReturnCell S n ∩ (sGapShift S)^[j] ⁻¹' A) else 0 := by
        intro n
        rw [tsum_eq_sum (s := Finset.range (n + 1))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          exact (ite_eq_left_iff.mpr fun hnot =>
            absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hnot).symm
        · intro j hj
          exact ite_eq_right_iff.mpr fun hle =>
            absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hj
      simp_rw [hrewrite]
      rw [tsum_comm]
      refine tsum_congr fun j => ?_
      have hinj :
          (∑' k : ℕ, μ (firstReturnCell S (j + k) ∩ (sGapShift S)^[j] ⁻¹' A)) =
          ∑' a : ℕ, if j ≤ a then μ (firstReturnCell S a ∩ (sGapShift S)^[j] ⁻¹' A) else 0 := by
        let g : ℕ → ℝ≥0∞ := fun a => μ (firstReturnCell S a ∩ (sGapShift S)^[j] ⁻¹' A)
        have hpart : ∀ N : ℕ,
            (∑ a ∈ Finset.range (j + N), if j ≤ a then g a else 0) =
              ∑ k ∈ Finset.range N, g (j + k) := by
          intro N
          induction N with
          | zero =>
            simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty]
            refine Finset.sum_eq_zero fun a ha => ?_
            exact ite_eq_right_iff.mpr fun hle =>
              absurd (Finset.mem_range.mp ha) (Nat.not_lt_of_ge hle)
          | succ N ih =>
            rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih,
              ite_eq_left_iff.mpr fun hnot => absurd (Nat.le_add_right j N) hnot]
        have hmono : Monotone (fun N : ℕ => ∑ a ∈ Finset.range (j + N), if j ≤ a then g a else 0) :=
          fun m n hmn => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_left hmn j))
        have hlim : Tendsto (fun N : ℕ => ∑ a ∈ Finset.range (j + N), if j ≤ a then g a else 0)
            atTop (nhds (∑' a : ℕ, if j ≤ a then g a else 0)) := by
          simp_rw [Nat.add_comm j]
          exact (tendsto_add_atTop_iff_nat j).mpr
            (ENNReal.tendsto_nat_tsum (fun a => if j ≤ a then g a else 0))
        have hlim' : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, g (j + k))
            atTop (nhds (∑' a : ℕ, if j ≤ a then g a else 0)) := by
          simpa only [hpart] using hlim
        rw [ENNReal.tsum_eq_iSup_nat]
        exact tendsto_nhds_unique
          (tendsto_atTop_iSup fun m n hmn => Finset.sum_le_sum_of_subset (Finset.range_mono hmn))
          hlim'
      exact hinj.symm
    rw [hdouble]
    simp_rw [tsum_firstReturnCell_measure hμ hzero _ hA]
    exact tsum_oneZeroPrefixSet_measure hμ hzero hA
  · intro n
    refine (Finset.measurable_sum _ fun j _ =>
      (measurable_const.indicator hA).comp ((measurable_sGapShift S).iterate j)).indicator
        (measurableSet_firstReturnCell S n) |>.aemeasurable

/-- **Kac's return-time formula**: for $\mu \in \mathcal{M}_\sigma(X_S)$ with
$\mu(\{0^\infty\}) = 0$, $\tau$ is $\nu$-integrable and $\int \tau\,d\nu = 1/\mu([1])$. -/
theorem integrable_returnTime_inducedMeasure {S : Set ℕ} (hS : S.Nonempty)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0) :
    Integrable (fun y => (returnTime S y : ℝ)) (inducedMeasure hS μ) ∧
      ∫ y, (returnTime S y : ℝ) ∂(inducedMeasure hS μ) = (μ.real (cylinderOne S))⁻¹ := by
  have ⟨hpos, hr_pos⟩ := measure_cylinderOne_pos hμ hzero
  have htop : μ (cylinderOne S) ≠ ⊤ := measure_ne_top μ _
  have hlint : (∫⁻ y, (returnTime S y : ℝ≥0∞) ∂(inducedMeasure hS μ)) = (μ (cylinderOne S))⁻¹ := by
    have heq : (fun y : RenewalSpace S => (returnTime S y : ℝ≥0∞)) =
        fun y => towerKernel y Set.univ := by
      ext y; exact (towerKernel_univ S y).symm
    rw [heq, lintegral_towerKernel_inducedMeasure hS hμ hzero MeasurableSet.univ,
      measure_univ, mul_one]
  have hint : Integrable (fun y => (returnTime S y : ℝ)) (inducedMeasure hS μ) := by
    have hmeas : Measurable (fun y : RenewalSpace S => (returnTime S y : ℝ)) :=
      measurable_from_top.comp (measurable_returnTime S)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have henn : (fun y : RenewalSpace S => ‖(returnTime S y : ℝ)‖ₑ) =
        fun y => (returnTime S y : ℝ≥0∞) := by
      ext y
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hasFiniteIntegral_def, henn, hlint]
    exact ENNReal.inv_lt_top.mpr hpos
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Nat.cast_nonneg _)
    hint.aestronglyMeasurable]
  have hofReal : (fun y : RenewalSpace S => ENNReal.ofReal (returnTime S y : ℝ)) =
      fun y => (returnTime S y : ℝ≥0∞) := by
    ext y; exact ENNReal.ofReal_natCast _
  rw [hofReal, hlint, ENNReal.toReal_inv, measureReal_def]

/-- Lifting the induced measure $\nu$ via the tower construction $L(\nu)$ recovers $\mu$. -/
theorem towerLift_inducedMeasure {S : Set ℕ} (hS : S.Nonempty)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0) :
    towerLift (inducedMeasure hS μ) = μ := by
  have ⟨hpos, hr_pos⟩ := measure_cylinderOne_pos hμ hzero
  have htop : μ (cylinderOne S) ≠ ⊤ := measure_ne_top μ _
  have ⟨_, hkac⟩ := integrable_returnTime_inducedMeasure hS hμ hzero
  ext A hA
  rw [towerLift_apply (inducedMeasure hS μ) hA,
    lintegral_towerKernel_inducedMeasure hS hμ hzero hA, hkac,
    ENNReal.ofReal_inv_of_pos hr_pos, inv_inv, measureReal_def,
    ENNReal.ofReal_toReal htop, ← mul_assoc, ENNReal.mul_inv_cancel hpos.ne' htop, one_mul]

/-- Induced integral identity `\eqref{eq:induced-integral}`:
$\int f\,d\mu = \frac{1}{m}\int F_f\,d\nu$ with $m = \int \tau\,d\nu = 1/\mu([1])$. -/
theorem integral_inducedMeasure {S : Set ℕ} (hS : S.Nonempty)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0)
    {f : SGapSpace S → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    ∫ x, f x ∂μ =
      (∫ y, (returnTime S y : ℝ) ∂(inducedMeasure hS μ))⁻¹ *
        ∫ y, returnSum f y ∂(inducedMeasure hS μ) := by
  have : IsProbabilityMeasure (inducedMeasure hS μ) :=
    isProbabilityMeasure_inducedMeasure hS hμ hzero
  have ⟨hm_int, _⟩ := integrable_returnTime_inducedMeasure hS hμ hzero
  calc
    ∫ x, f x ∂μ = ∫ x, f x ∂(towerLift (inducedMeasure hS μ)) := by
      rw [towerLift_inducedMeasure hS hμ hzero]
    _ = (∫ y, (returnTime S y : ℝ) ∂(inducedMeasure hS μ))⁻¹ *
          ∫ y, returnSum f y ∂(inducedMeasure hS μ) :=
      integral_towerLift hm_int hf_meas hf_bdd

/-- Shift invariance of the induced measure $\nu \in \mathcal{M}_\sigma(Y_S)$. -/
theorem measurePreserving_renewalShift_inducedMeasure {S : Set ℕ} (hS : S.Nonempty)
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (sGapShift S) μ μ) (hzero : μ {zeroSeq S} = 0) :
    MeasurePreserving (renewalShift S) (inducedMeasure hS μ) (inducedMeasure hS μ) := by
  refine ⟨measurable_renewalShift S, ?_⟩
  have hnull : μ (cylinderOne S \ recurrentCylinderOne S) = 0 :=
    measure_sdiff_recurrentCylinderOne hμ hzero
  ext B hB
  rw [Measure.map_apply (measurable_renewalShift S) hB, inducedMeasure,
    Measure.map_apply (measurable_renewalDecode S hS) ((measurable_renewalShift S) hB),
    Measure.map_apply (measurable_renewalDecode S hS) hB,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [Measure.restrict_apply ((measurable_renewalDecode S hS) ((measurable_renewalShift S) hB)),
    Measure.restrict_apply ((measurable_renewalDecode S hS) hB)]
  let E := renewalEncode S '' B
  have hE_sub_rec : E ⊆ recurrentCylinderOne S := by
    rintro _ ⟨y, _, rfl⟩
    exact renewalEncode_mem_recurrentCylinderOne S y
  have hE_meas : MeasurableSet E := by
    have heq : E = recurrentCylinderOne S ∩ (renewalDecode S hS) ⁻¹' B := by
      ext x
      simp only [E, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨y, hyB, rfl⟩
        exact ⟨renewalEncode_mem_recurrentCylinderOne S y,
          by rwa [renewalDecode_renewalEncode]⟩
      · rintro ⟨hx, hxB⟩
        exact ⟨renewalDecode S hS x, hxB, renewalEncode_renewalDecode hS hx⟩
    rw [heq]
    exact (measurableSet_recurrentCylinderOne S).inter ((measurable_renewalDecode S hS) hB)
  have hrec_lhs :
      μ (((renewalDecode S hS) ⁻¹' ((renewalShift S) ⁻¹' B)) ∩ cylinderOne S) =
      μ (((renewalDecode S hS) ⁻¹' ((renewalShift S) ⁻¹' B)) ∩ recurrentCylinderOne S) := by
    refine measure_congr ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx_not_diff
    refine ⟨fun ⟨hxB, hx1⟩ => ⟨hxB, ?_⟩, fun ⟨hxB, hx⟩ => ⟨hxB, hx.1⟩⟩
    by_contra hnot
    exact hx_not_diff ⟨hx1, hnot⟩
  have hrec_rhs :
      μ (((renewalDecode S hS) ⁻¹' B) ∩ cylinderOne S) = μ E := by
    have heq : ((renewalDecode S hS) ⁻¹' B) ∩ recurrentCylinderOne S = E := by
      ext x
      simp only [E, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hxB, hx⟩
        exact ⟨renewalDecode S hS x, hxB, renewalEncode_renewalDecode hS hx⟩
      · rintro ⟨y, hyB, rfl⟩
        exact ⟨by rwa [renewalDecode_renewalEncode],
          renewalEncode_mem_recurrentCylinderOne S y⟩
    rw [← heq]
    refine measure_congr ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx_not_diff
    refine ⟨fun ⟨hxB, hx1⟩ => ⟨hxB, ?_⟩, fun ⟨hxB, hx⟩ => ⟨hxB, hx.1⟩⟩
    by_contra hnot
    exact hx_not_diff ⟨hx1, hnot⟩
  rw [hrec_lhs, hrec_rhs]
  have hdecomp :
      (((renewalDecode S hS) ⁻¹' ((renewalShift S) ⁻¹' B)) ∩ recurrentCylinderOne S) =
      ⋃ n : ℕ, (oneZeroPrefixSet S n ∩ (sGapShift S)^[n + 1] ⁻¹' E) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨hxB, hx⟩
      let r := returnTime S (renewalDecode S hS x)
      have hr1 : 1 ≤ r := one_le_returnTime S _
      have hcell : x ∈ firstReturnCell S (r - 1) := by
        rw [mem_firstReturnCell_iff_returnTime hS hx]
        exact (Nat.sub_add_cancel hr1).symm
      refine ⟨r - 1, hcell.1, ?_⟩
      rw [Nat.sub_add_cancel hr1]
      refine ⟨renewalDecode S hS ((sGapShift S)^[r] x), ?_, ?_⟩
      · rw [renewalDecode_sGapShift_returnTime hS hx]
        exact hxB
      · exact renewalEncode_renewalDecode hS
          (sGapShift_returnTime_of_mem_recurrentCylinderOne hS hx)
    · rintro ⟨n, h10, y, hyB, hyE⟩
      have hx_cyl : x ∈ cylinderOne S := h10.1
      have hx_rec : x ∈ recurrentCylinderOne S := by
        refine ⟨hx_cyl, fun N => ?_⟩
        obtain ⟨k, hkN, hky⟩ := (renewalEncode_mem_recurrentCylinderOne S y).2 N
        refine ⟨k + (n + 1), by omega, ?_⟩
        have hsh : ((sGapShift S)^[n + 1] x : ℕ → Bool) k = true := by
          rw [← hyE]; exact hky
        simpa [sGapShift_iterate_apply, Nat.add_assoc] using hsh
      have hr_eq : returnTime S (renewalDecode S hS x) = n + 1 := by
        rw [← mem_firstReturnCell_iff_returnTime hS hx_rec]
        refine ⟨h10, fun h10' => ?_⟩
        have hfalse := h10'.2 (n + 1) (Nat.succ_pos n) le_rfl
        have htrue : (x : ℕ → Bool) (n + 1) = true := by
          have hsh : ((sGapShift S)^[n + 1] x : ℕ → Bool) 0 = true := by
            rw [← hyE]; exact renewalEncodeSeq_zero S y
          simpa [sGapShift_iterate_apply] using hsh
        rw [htrue] at hfalse; cases hfalse
      refine ⟨?_, hx_rec⟩
      rw [← renewalDecode_sGapShift_returnTime hS hx_rec, hr_eq, ← hyE,
        renewalDecode_renewalEncode]
      exact hyB
  have hdisj : Pairwise fun m n : ℕ =>
      Disjoint (oneZeroPrefixSet S m ∩ (sGapShift S)^[m + 1] ⁻¹' E)
        (oneZeroPrefixSet S n ∩ (sGapShift S)^[n + 1] ⁻¹' E) := by
    have hlt_disj : ∀ {m n : ℕ}, m < n →
        Disjoint (oneZeroPrefixSet S m ∩ (sGapShift S)^[m + 1] ⁻¹' E)
          (oneZeroPrefixSet S n ∩ (sGapShift S)^[n + 1] ⁻¹' E) := by
      intro m n hlt
      rw [disjoint_left]
      intro x hxm hxn
      have htrue : (x : ℕ → Bool) (m + 1) = true := by
        have h1 : ((sGapShift S)^[m + 1] x : ℕ → Bool) 0 = true := (hE_sub_rec hxm.2).1
        simpa [sGapShift_iterate_apply] using h1
      have hfalse : (x : ℕ → Bool) (m + 1) = false :=
        hxn.1.2 (m + 1) (Nat.succ_pos m) (Nat.succ_le_of_lt hlt)
      rw [htrue] at hfalse; cases hfalse
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hlt_disj hlt
    · exact absurd rfl hmn
    · exact (hlt_disj hgt).symm
  rw [hdecomp, measure_iUnion hdisj fun n =>
    (measurableSet_oneZeroPrefixSet S n).inter ((measurable_sGapShift S).iterate (n + 1) hE_meas)]
  have hstep : ∀ n : ℕ,
      μ (oneZeroPrefixSet S n ∩ (sGapShift S)^[n + 1] ⁻¹' E) +
        μ (zeroPrefixSet S n ∩ (sGapShift S)^[n + 1] ⁻¹' E) =
      if n = 0 then μ E else μ (zeroPrefixSet S (n - 1) ∩ (sGapShift S)^[n] ⁻¹' E) := by
    intro n
    rcases n with _ | n
    · simp only [↓reduceIte, zero_add, Function.iterate_one]
      have hunion : (oneZeroPrefixSet S 0 ∩ (sGapShift S) ⁻¹' E) ∪
          (zeroPrefixSet S 0 ∩ (sGapShift S) ⁻¹' E) = (sGapShift S) ⁻¹' E := by
        ext x
        simp only [mem_union, mem_inter_iff, oneZeroPrefixSet_zero, mem_cylinderOne_iff,
          zeroPrefixSet, Set.mem_ofPred_eq, mem_preimage]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h
          cases hx0 : (x : ℕ → Bool) 0
          · refine Or.inr ⟨fun i hi => ?_, h⟩
            have : i = 0 := by omega
            subst this; exact hx0
          · exact Or.inl ⟨rfl, h⟩
      have hdisj0 := disjoint_oneZeroPrefixSet_inter_zeroPrefixSet S 0
        ((sGapShift S) ⁻¹' E) ((sGapShift S) ⁻¹' E)
      rw [← measure_union hdisj0 ((measurableSet_zeroPrefixSet S 0).inter
        ((measurable_sGapShift S) hE_meas)), hunion, hμ.measure_preimage hE_meas.nullMeasurableSet]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact measure_oneZeroPrefixSet_succ hμ n (n + 1) hE_meas
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1),
        μ (oneZeroPrefixSet S n ∩ (sGapShift S)^[n + 1] ⁻¹' E)) +
        μ (zeroPrefixSet S N ∩ (sGapShift S)^[N + 1] ⁻¹' E) = μ E := by
    intro N
    induction N with
    | zero => simpa using hstep 0
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hs := hstep (N + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hs
      rw [hs, ih]
  have htend_zero : Tendsto (fun N : ℕ => μ (zeroPrefixSet S N)) atTop (nhds 0) := by
    have ht := tendsto_measure_iInter_atTop
      (fun N => (measurableSet_zeroPrefixSet S N).nullMeasurableSet) (zeroPrefixSet_antitone S)
      ⟨0, measure_ne_top μ _⟩
    rw [iInter_zeroPrefixSet, hzero] at ht
    exact ht
  have htend_tail : Tendsto (fun N : ℕ =>
      μ (zeroPrefixSet S N ∩ (sGapShift S)^[N + 1] ⁻¹' E)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_zero
      (fun _ => bot_le) (fun N => measure_mono inter_subset_left)
  have hlim : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (N + 1), μ (oneZeroPrefixSet S n ∩ (sGapShift S)^[n + 1] ⁻¹' E))
      atTop (nhds (μ E)) := by
    have hlim_sum : Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range (N + 1), μ (oneZeroPrefixSet S n ∩ (sGapShift S)^[n + 1] ⁻¹' E)) +
          μ (zeroPrefixSet S N ∩ (sGapShift S)^[N + 1] ⁻¹' E)) atTop (nhds (μ E)) := by
      simp_rw [hpartial]
      exact tendsto_const_nhds
    simpa using ENNReal.Tendsto.sub hlim_sum htend_tail (Or.inl (measure_ne_top μ _))
  have hlim_shift : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, μ (oneZeroPrefixSet S n ∩ (sGapShift S)^[n + 1] ⁻¹' E))
      atTop (nhds (μ E)) :=
    (tendsto_add_atTop_iff_nat 1).mp hlim
  have hmono : Monotone (fun N : ℕ =>
      ∑ n ∈ Finset.range N, μ (oneZeroPrefixSet S n ∩ (sGapShift S)^[n + 1] ⁻¹' E)) :=
    fun m n hmn => Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
  rw [ENNReal.tsum_eq_iSup_nat]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim_shift

end Papers.arxiv_2606_17031

end
