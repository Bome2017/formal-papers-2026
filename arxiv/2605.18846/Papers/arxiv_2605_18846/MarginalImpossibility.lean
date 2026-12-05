/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Hayashi, "Lost and Found in
   Translation: Variational Diagnostics for Neural Codebook Channels", arXiv:2605.18846 (v1),
   https://arxiv.org/abs/2605.18846v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Combinatorics.Derangements.Basic
public import Papers.arxiv_2605_18846.Defs

import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Marginal Impossibility and Closed-Form Channel Separations

Formalizes Section 3 (`sec:universal-consequences`), Appendix A.4 (`app:nonuniform-impossibility`),
and Appendix F.3 (`app:closed-form-separations`) of Yusuke Hayashi, *Lost and Found in Translation:
Variational Diagnostics for Neural Codebook Channels* (`arXiv:2605.18846v1`).

## Main declarations

- `uniformFinMeasure`, `activeCodeCount`, `matchedTableAgreement`: uniform finite distributions,
  active code counts, and permutation-matched agreement.
- `permChannel`, `diagChannel`, `permCodebookSystem`: deterministic permutation and diagonal
  codebook channels and their `VAECodebookSystem` realizations.
- `marginal_impossibility_of_derangement`, `marginal_impossibility`: constructive marginal
  impossibility (`prop:marginal-impossibility`) and raw-vs-matched separation
  (`rem:raw-vs-matched`).
- `ambiguity_range_permChannel`, `two_mul_measureReal_sub_one_le_tableAgreement`,
  `zeroAgreementCoupling`, `exists_coupling_marginals_eq_and_tableAgreement_eq_zero_iff`:
  non-uniform permutation ambiguity and exact identical-marginal coupling characterization
  (`app:nonuniform-impossibility`).
- `trivialCollapseTable`, `manyToOneTable`, `agreement_and_effectiveCodeRate_independence`:
  closed-form separation examples (`app:closed-form-separations`) and independence of agreement
  and effective code rate (`rem:agreement-collapse`).
-/

public section

namespace Papers.arxiv_2605_18846

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

section BasicDiagnostics

/-- Uniform probability measure on `Fin K` for `K ≠ 0`. -/
noncomputable def uniformFinMeasure (K : ℕ) [NeZero K] : Measure (Fin K) :=
  (PMF.uniformFintype (Fin K)).toMeasure

theorem uniformFinMeasure_def (K : ℕ) [NeZero K] :
    uniformFinMeasure K = (PMF.uniformFintype (Fin K)).toMeasure := by rfl

/-- `uniformFinMeasure K` is a probability measure on `Fin K`. -/
instance instIsProbabilityMeasureUniformFinMeasure (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (uniformFinMeasure K) := by
  rw [uniformFinMeasure_def]; infer_instance

@[simp, grind =]
theorem uniformFinMeasure_singleton (K : ℕ) [NeZero K] (i : Fin K) :
    uniformFinMeasure K {i} = (K : ℝ≥0∞)⁻¹ := by
  rw [uniformFinMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    PMF.uniformFintype_apply, Fintype.card_fin]

@[simp]
theorem uniformFinMeasure_real_singleton (K : ℕ) [NeZero K] (i : Fin K) :
    (uniformFinMeasure K).real {i} = (K : ℝ)⁻¹ := by
  rw [Measure.real, uniformFinMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Shannon entropy of `uniformFinMeasure K` equals `Real.log K`. -/
theorem shannonEntropyReal_uniformFinMeasure (K : ℕ) [NeZero K] :
    shannonEntropyReal (uniformFinMeasure K) = Real.log K := by
  rw [uniformFinMeasure_def, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin K))).2 rfl, Fintype.card_fin]

/-- Number of active codes `i` carrying nonzero probability mass `μ {i} ≠ 0`. -/
noncomputable def activeCodeCount {𝓚 : Type*} [MeasurableSpace 𝓚] (μ : Measure 𝓚) : ℕ :=
  Nat.card {i : 𝓚 // μ {i} ≠ 0}

theorem activeCodeCount_def {𝓚 : Type*} [MeasurableSpace 𝓚] (μ : Measure 𝓚) :
    activeCodeCount μ = Nat.card {i : 𝓚 // μ {i} ≠ 0} := by rfl

/-- The active code count never exceeds the cardinality of a finite codebook. -/
theorem activeCodeCount_le_card {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚] (μ : Measure 𝓚) :
    activeCodeCount μ ≤ Fintype.card 𝓚 := by
  rw [activeCodeCount_def, Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _

@[simp, grind =]
theorem activeCodeCount_dirac {𝓚 : Type*} [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] (a : 𝓚) : activeCodeCount (Measure.dirac a) = 1 := by
  rw [activeCodeCount_def]
  have heq : {i : 𝓚 // Measure.dirac a {i} ≠ 0} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨a, by simp [Measure.dirac_apply']⟩
      left_inv := by
        rintro ⟨i, hi⟩; ext; by_contra hne; apply hi
        rw [Measure.dirac_apply' _ (measurableSet_singleton i), Set.indicator_of_notMem]
        simpa [eq_comm] using hne
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_unique]

/-- Active code count is invariant under measurable equivalences of the alphabet. -/
theorem activeCodeCount_map_equiv {𝓚₁ 𝓚₂ : Type*} [MeasurableSpace 𝓚₁] [MeasurableSpace 𝓚₂]
    [MeasurableSingletonClass 𝓚₂] (e : 𝓚₁ ≃ᵐ 𝓚₂) (μ : Measure 𝓚₁) :
    activeCodeCount (μ.map e) = activeCodeCount μ := by
  rw [activeCodeCount_def, activeCodeCount_def]
  have hmem : ∀ j : 𝓚₂, (μ.map e) {j} ≠ 0 ↔ μ {e.symm j} ≠ 0 := fun j ↦ by
    have hpre : e ⁻¹' ({j} : Set 𝓚₂) = {e.symm j} := by ext x; simp [e.eq_symm_apply]
    rw [Measure.map_apply e.measurable (measurableSet_singleton j), hpre]
  exact Nat.card_congr
    { toFun := fun j ↦ ⟨e.symm j.1, (hmem j.1).mp j.2⟩
      invFun := fun i ↦ ⟨e i.1, (hmem (e i.1)).mpr (by simpa using i.2)⟩
      left_inv := fun j ↦ Subtype.ext (e.apply_symm_apply j.1)
      right_inv := fun i ↦ Subtype.ext (e.symm_apply_apply i.1) }

@[simp]
theorem activeCodeCount_uniformFinMeasure (K : ℕ) [NeZero K] :
    activeCodeCount (uniformFinMeasure K) = K := by
  rw [activeCodeCount_def]
  have heq : {i : Fin K // uniformFinMeasure K {i} ≠ 0} ≃ Fin K :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, by
        rw [uniformFinMeasure_singleton]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top K)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Hungarian permutation-matched agreement $\max_{\sigma \in S_K} \sum_i P(i, \sigma(i))$
(`rem:raw-vs-matched`). -/
noncomputable def matchedTableAgreement {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    (P : Measure (𝓚 × 𝓚)) : ℝ :=
  ⨆ σ : Equiv.Perm 𝓚, ∑ i : 𝓚, P.real {(i, σ i)}

theorem matchedTableAgreement_def {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    (P : Measure (𝓚 × 𝓚)) :
    matchedTableAgreement P = ⨆ σ : Equiv.Perm 𝓚, ∑ i : 𝓚, P.real {(i, σ i)} := by rfl

/-- The matched agreement bounds the permuted diagonal sum for every permutation `σ`. -/
theorem le_matchedTableAgreement {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    (P : Measure (𝓚 × 𝓚)) (σ : Equiv.Perm 𝓚) :
    (∑ i : 𝓚, P.real {(i, σ i)}) ≤ matchedTableAgreement P := by
  rw [matchedTableAgreement_def]
  exact le_ciSup (Set.finite_range fun τ : Equiv.Perm 𝓚 ↦ ∑ i : 𝓚, P.real {(i, τ i)}).bddAbove σ

/-- Raw table agreement never exceeds permutation-matched table agreement. -/
theorem tableAgreement_le_matchedTableAgreement {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    (P : Measure (𝓚 × 𝓚)) : tableAgreement P ≤ matchedTableAgreement P := by
  rw [tableAgreement_def]; exact le_matchedTableAgreement P (Equiv.refl 𝓚)

/-- Permutation-matched table agreement of a probability measure is at most `1`. -/
theorem matchedTableAgreement_le_one {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] (P : Measure (𝓚 × 𝓚)) [IsProbabilityMeasure P] :
    matchedTableAgreement P ≤ 1 := by
  rw [matchedTableAgreement_def]
  refine ciSup_le fun σ ↦ ?_
  have hdisj : Pairwise fun i j : 𝓚 ↦ Disjoint ({(i, σ i)} : Set (𝓚 × 𝓚)) {(j, σ j)} :=
    fun i j hij ↦ by simp [hij]
  rw [← measureReal_iUnion_fintype hdisj (fun i ↦ measurableSet_singleton (i, σ i))]
  exact (measureReal_mono (μ := P) (Set.subset_univ _)).trans_eq probReal_univ

/-- There exists a permutation attaining `matchedTableAgreement P`. -/
theorem exists_perm_eq_matchedTableAgreement {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    (P : Measure (𝓚 × 𝓚)) :
    ∃ σ : Equiv.Perm 𝓚, matchedTableAgreement P = ∑ i : 𝓚, P.real {(i, σ i)} := by
  have : Nonempty (Equiv.Perm 𝓚) := ⟨Equiv.refl 𝓚⟩
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun τ : Equiv.Perm 𝓚 ↦ ∑ i : 𝓚, P.real {(i, τ i)}
  exact ⟨σ, le_antisymm (by rw [matchedTableAgreement_def]; exact ciSup_le hσ)
    (le_matchedTableAgreement P σ)⟩

end BasicDiagnostics

section PermutationChannels

/-- Deterministic permutation channel $P_\pi(i, j) = \mu(\{i\})\mathbf{1}\{j = \pi(i)\}$
(`prop:marginal-impossibility`, `app:nonuniform-impossibility`). -/
noncomputable def permChannel {𝓚 : Type*} [MeasurableSpace 𝓚] (μ : Measure 𝓚)
    (π : Equiv.Perm 𝓚) : Measure (𝓚 × 𝓚) :=
  μ.map fun i ↦ (i, π i)

theorem permChannel_def {𝓚 : Type*} [MeasurableSpace 𝓚] (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) :
    permChannel μ π = μ.map fun i ↦ (i, π i) := by rfl

/-- Deterministic diagonal channel $P_{\mathrm{id}}(i, j) = \mu(\{i\})\mathbf{1}\{j = i\}$. -/
noncomputable def diagChannel {𝓚 : Type*} [MeasurableSpace 𝓚] (μ : Measure 𝓚) :
    Measure (𝓚 × 𝓚) :=
  permChannel μ (Equiv.refl 𝓚)

theorem diagChannel_def {𝓚 : Type*} [MeasurableSpace 𝓚] (μ : Measure 𝓚) :
    diagChannel μ = permChannel μ (Equiv.refl 𝓚) := by rfl

section CountablePermChannel

variable {𝓚 : Type*} [Countable 𝓚] [MeasurableSpace 𝓚] [MeasurableSingletonClass 𝓚]

private lemma measurable_perm_pair (π : Equiv.Perm 𝓚) : Measurable fun i : 𝓚 ↦ (i, π i) :=
  measurable_id.prodMk (measurable_of_countable π)

/-- `permChannel μ π` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasurePermChannel (μ : Measure 𝓚) [IsProbabilityMeasure μ]
    (π : Equiv.Perm 𝓚) : IsProbabilityMeasure (permChannel μ π) := by
  rw [permChannel_def]
  have := (measurable_perm_pair π).aemeasurable (μ := μ); infer_instance

/-- On the graph of `π`, `permChannel μ π` assigns mass `μ {i}` to `{(i, π i)}`. -/
theorem permChannel_singleton_apply_eq (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) (i : 𝓚) :
    (permChannel μ π) {(i, π i)} = μ {i} := by
  rw [permChannel_def, Measure.map_apply (measurable_perm_pair π) (measurableSet_singleton _)]
  have hpre : (fun k : 𝓚 ↦ (k, π k)) ⁻¹' {(i, π i)} = {i} := by ext k; simp
  rw [hpre]

/-- Off the graph of `π`, `permChannel μ π` assigns zero mass to `{(i, j)}`. -/
theorem permChannel_singleton_of_ne (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) {i j : 𝓚}
    (h : j ≠ π i) : (permChannel μ π) {(i, j)} = 0 := by
  rw [permChannel_def, Measure.map_apply (measurable_perm_pair π) (measurableSet_singleton _)]
  have hpre : (fun k : 𝓚 ↦ (k, π k)) ⁻¹' {(i, j)} = ∅ := by
    ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
      Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl; exact h.symm
  rw [hpre, measure_empty]

@[simp, grind =]
theorem permChannel_singleton [DecidableEq 𝓚] (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) (i j : 𝓚) :
    (permChannel μ π) {(i, j)} = if j = π i then μ {i} else 0 := by
  by_cases h : j = π i
  · subst h; rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim), permChannel_singleton_apply_eq]
  · rw [ite_eq_right_iff.mpr (fun he ↦ (h he).elim), permChannel_singleton_of_ne _ _ h]

@[simp]
theorem permChannel_real_singleton [DecidableEq 𝓚] (μ : Measure 𝓚) (π : Equiv.Perm 𝓚)
    (i j : 𝓚) : (permChannel μ π).real {(i, j)} = if j = π i then μ.real {i} else 0 := by
  rw [Measure.real, permChannel_singleton]; split_ifs <;> simp [Measure.real]

@[simp]
theorem fst_permChannel (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) :
    (permChannel μ π).fst = μ := by
  rw [permChannel_def, Measure.fst, Measure.map_map measurable_fst (measurable_perm_pair π)]
  exact Measure.map_id

@[simp]
theorem snd_permChannel (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) :
    (permChannel μ π).snd = μ.map π := by
  rw [permChannel_def, Measure.snd, Measure.map_map measurable_snd (measurable_perm_pair π)]; rfl

/-- Singleton mass of the second marginal of `permChannel μ π` at `j` equals `μ {π.symm j}`. -/
theorem snd_permChannel_singleton (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) (j : 𝓚) :
    (permChannel μ π).snd {j} = μ {π.symm j} := by
  have hpre : (π : 𝓚 → 𝓚) ⁻¹' {j} = {π.symm j} := by ext i; simp [Equiv.eq_symm_apply]
  rw [snd_permChannel, Measure.map_apply (measurable_of_countable π) (measurableSet_singleton j),
    hpre]

/-- Real singleton mass of the second marginal of `permChannel μ π` at `j`. -/
theorem snd_permChannel_real_singleton (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) (j : 𝓚) :
    (permChannel μ π).snd.real {j} = μ.real {π.symm j} := by
  rw [Measure.real, snd_permChannel_singleton, Measure.real]

private def permMeasurableEquiv (π : Equiv.Perm 𝓚) : 𝓚 ≃ᵐ 𝓚 :=
  ⟨π, measurable_of_countable π, measurable_of_countable π.symm⟩

/-- The second marginal of `permChannel μ π` has the same active code count as `μ`. -/
theorem activeCodeCount_snd_permChannel (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) :
    activeCodeCount (permChannel μ π).snd = activeCodeCount μ := by
  rw [snd_permChannel]; exact activeCodeCount_map_equiv (permMeasurableEquiv π) μ

end CountablePermChannel

section FinitePermChannel

variable {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚] [MeasurableSingletonClass 𝓚]

/-- Every permutation channel with uniform first marginal also has uniform second marginal. -/
theorem snd_permChannel_uniformFinMeasure {K : ℕ} [NeZero K] (π : Equiv.Perm (Fin K)) :
    (permChannel (uniformFinMeasure K) π).snd = uniformFinMeasure K := by
  rw [snd_permChannel]
  refine Measure.ext_of_singleton fun j ↦ ?_
  have hpre : (π : Fin K → Fin K) ⁻¹' {j} = {π.symm j} := by ext i; simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply (measurable_of_finite π) (measurableSet_singleton j), hpre,
    uniformFinMeasure_singleton, uniformFinMeasure_singleton]

/-- The second marginal of `permChannel μ π` has the same Shannon entropy as `μ`. -/
theorem shannonEntropyReal_snd_permChannel (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) :
    shannonEntropyReal (permChannel μ π).snd = shannonEntropyReal μ := by
  rw [snd_permChannel]; exact shannonEntropyReal_map_equiv (permMeasurableEquiv π) μ

/-- Mutual information of a deterministic permutation channel equals the marginal Shannon
entropy: $I(C^{\mathrm{enc}}; C^{\mathrm{dec}}) = H(\mu)$ (`prop:marginal-impossibility`,
`app:nonuniform-impossibility`). -/
theorem mutualInfo_permChannel (μ : Measure 𝓚) [IsProbabilityMeasure μ] (π : Equiv.Perm 𝓚) :
    mutualInfo (permChannel μ π) = ENNReal.ofReal (shannonEntropyReal μ) := by
  classical
  let ρ : Measure (𝓚 × 𝓚) := permChannel μ π
  let R : Measure (𝓚 × 𝓚) := ρ.fst.prod ρ.snd
  let P : Matrix 𝓚 𝓚 ℝ := Matrix.of fun i j ↦ ρ.real {(i, j)}
  let K : Matrix 𝓚 𝓚 ℝ := Matrix.of fun i j ↦ R.real {(i, j)}
  have hPK : ∀ i j, K i j = 0 → P i j = 0 := fun i j hK ↦ by
    have hpre : (π : 𝓚 → 𝓚) ⁻¹' {j} = {π.symm j} := by ext k; simp [Equiv.eq_symm_apply]
    have hKeq : K i j = μ.real {i} * μ.real {π.symm j} := by
      dsimp only [K, R, ρ]
      rw [Matrix.of_apply, fst_permChannel, snd_permChannel, Measure.real,
        ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
        Measure.map_apply (measurable_of_finite π) (measurableSet_singleton j), hpre]; rfl
    rw [hKeq, mul_eq_zero] at hK
    dsimp only [P, ρ]; rw [Matrix.of_apply, permChannel_real_singleton]
    split_ifs with h
    · subst h; rcases hK with h0 | h0 <;> simpa using h0
    · rfl
  have hprobR : IsProbabilityMeasure R := by dsimp only [R, ρ]; infer_instance
  rw [mutualInfo_def]; change klDiv ρ R = _
  rw [Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton ρ R P K
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hPK,
    probReal_univ (μ := R), probReal_univ (μ := ρ), add_sub_cancel_right]
  congr 1
  rw [Matrix.relEntropy_def, shannonEntropyReal_def]
  simp only [P, K, ρ, R, Matrix.of_apply, fst_permChannel, snd_permChannel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hj_single : ∀ j : 𝓚, j ≠ π i →
      ((permChannel μ π).real {(i, j)} * Real.log ((permChannel μ π).real {(i, j)}) -
        (permChannel μ π).real {(i, j)} * Real.log ((μ.prod (μ.map π)).real {(i, j)})) = 0 :=
    fun j hj ↦ by rw [permChannel_real_singleton, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; simp
  rw [Finset.sum_eq_single (π i) (fun j _ hj ↦ hj_single j hj) (by simp),
    permChannel_real_singleton, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hpre : (π : 𝓚 → 𝓚) ⁻¹' {π i} = {i} := by ext k; simp
  have hprod : (μ.prod (μ.map π)).real {(i, π i)} = μ.real {i} * μ.real {i} := by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      Measure.map_apply (measurable_of_finite π) (measurableSet_singleton (π i)), hpre]; rfl
  rw [hprod]
  by_cases hi0 : μ.real {i} = 0
  · simp [hi0, Real.negMulLog]
  · rw [Real.log_mul hi0 hi0, Real.negMulLog]; ring

/-- Real-valued mutual information of `permChannel μ π` equals `shannonEntropyReal μ`. -/
theorem toReal_mutualInfo_permChannel (μ : Measure 𝓚) [IsProbabilityMeasure μ]
    (π : Equiv.Perm 𝓚) :
    (mutualInfo (permChannel μ π)).toReal = shannonEntropyReal μ := by
  rw [mutualInfo_permChannel, ENNReal.toReal_ofReal (shannonEntropyReal_nonneg μ)]

/-- Table agreement of `permChannel μ π` is the `μ`-mass of fixed points of `π`. -/
theorem tableAgreement_permChannel [DecidableEq 𝓚] (μ : Measure 𝓚) (π : Equiv.Perm 𝓚) :
    tableAgreement (permChannel μ π) = ∑ i : 𝓚, if π i = i then μ.real {i} else 0 := by
  rw [tableAgreement_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [permChannel_real_singleton]
  by_cases h : π i = i
  · simp [h]
  · simp [h, Ne.symm h]

/-- The diagonal channel has table agreement `1`. -/
theorem tableAgreement_diagChannel (μ : Measure 𝓚) [IsProbabilityMeasure μ] :
    tableAgreement (diagChannel μ) = 1 := by
  classical
  rw [diagChannel_def, tableAgreement_permChannel]
  simp only [Equiv.refl_apply, ↓reduceIte]
  have hdisj : Pairwise fun i j : 𝓚 ↦ Disjoint ({i} : Set 𝓚) {j} := fun i j h ↦ by simp [h]
  rw [← measureReal_iUnion_fintype hdisj (fun i ↦ measurableSet_singleton i),
    Set.iUnion_of_singleton, probReal_univ]

/-- Any derangement permutation channel has table agreement `0`. -/
theorem tableAgreement_permChannel_of_mem_derangements (μ : Measure 𝓚)
    {π : Equiv.Perm 𝓚} (hπ : π ∈ derangements 𝓚) :
    tableAgreement (permChannel μ π) = 0 := by
  rw [tableAgreement_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Measure.real, permChannel_singleton_of_ne μ π (Ne.symm (hπ i))]; simp

/-- Every permutation channel has permutation-matched table agreement `1`. -/
theorem matchedTableAgreement_permChannel (μ : Measure 𝓚) [IsProbabilityMeasure μ]
    (π : Equiv.Perm 𝓚) :
    matchedTableAgreement (permChannel μ π) = 1 := by
  refine le_antisymm (matchedTableAgreement_le_one _) ?_
  have h1 := le_matchedTableAgreement (permChannel μ π) π
  have hterm : ∀ i : 𝓚, (permChannel μ π).real {(i, π i)} = μ.real {i} := fun i ↦ by
    rw [Measure.real, permChannel_singleton_apply_eq, Measure.real]
  have hdisj : Pairwise fun i j : 𝓚 ↦ Disjoint ({i} : Set 𝓚) {j} := fun i j h ↦ by simp [h]
  simp_rw [hterm] at h1
  rw [← measureReal_iUnion_fintype hdisj (fun i ↦ measurableSet_singleton i),
    Set.iUnion_of_singleton, probReal_univ] at h1
  exact h1

end FinitePermChannel

end PermutationChannels

section MarginalImpossibility

/-- Cyclic shift $i \mapsto i + 1$ on `Fin K`, a concrete derangement for $K \ge 2$. -/
def cyclicShiftPerm (K : ℕ) [NeZero K] : Equiv.Perm (Fin K) :=
  Equiv.addRight (1 : Fin K)

theorem cyclicShiftPerm_def (K : ℕ) [NeZero K] :
    cyclicShiftPerm K = Equiv.addRight (1 : Fin K) := by rfl

@[simp]
theorem cyclicShiftPerm_apply (K : ℕ) [NeZero K] (i : Fin K) :
    cyclicShiftPerm K i = i + 1 := by rfl

/-- The cyclic shift on `Fin K` is a derangement whenever `2 ≤ K`. -/
theorem cyclicShiftPerm_mem_derangements {K : ℕ} [NeZero K] (hK : 2 ≤ K) :
    cyclicShiftPerm K ∈ derangements (Fin K) := by
  intro i hi
  rw [cyclicShiftPerm_apply] at hi
  have h1 : (1 : Fin K) = 0 := add_left_cancel (a := i) (by simpa using hi)
  have hval := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt (by omega : 1 < K)] at hval

/-- Every `Fin K` with `2 ≤ K` admits a derangement. -/
theorem exists_derangement_fin {K : ℕ} (hK : 2 ≤ K) :
    ∃ π : Equiv.Perm (Fin K), π ∈ derangements (Fin K) := by
  have : NeZero K := ⟨by omega⟩
  exact ⟨cyclicShiftPerm K, cyclicShiftPerm_mem_derangements hK⟩

/-- Every finite type of cardinality at least `2` admits a derangement. -/
theorem exists_derangement_of_two_le_card {𝓚 : Type*} [Fintype 𝓚]
    (hK : 2 ≤ Fintype.card 𝓚) : ∃ π : Equiv.Perm 𝓚, π ∈ derangements 𝓚 := by
  obtain ⟨π, hπ⟩ := exists_derangement_fin hK
  exact ⟨(Equiv.derangementsCongr (Fintype.equivFin 𝓚)).symm ⟨π, hπ⟩,
    ((Equiv.derangementsCongr (Fintype.equivFin 𝓚)).symm ⟨π, hπ⟩).2⟩

/-- **Proposition (`prop:marginal-impossibility`) & Remark (`rem:raw-vs-matched`)**, explicit
derangement version: `P = diagChannel (uniformFinMeasure K)` and `P' = permChannel ... π` share
uniform marginals, entropies `log K`, active counts `K`, and mutual information `log K`, yet
`tableAgreement P = 1`, `tableAgreement P' = 0`, and `matchedTableAgreement P' = 1`. -/
theorem marginal_impossibility_of_derangement {K : ℕ} [NeZero K] {π : Equiv.Perm (Fin K)}
    (hπ : π ∈ derangements (Fin K)) :
    let P := diagChannel (uniformFinMeasure K)
    let P' := permChannel (uniformFinMeasure K) π
    IsProbabilityMeasure P ∧ IsProbabilityMeasure P' ∧
      P.fst = uniformFinMeasure K ∧ P'.fst = uniformFinMeasure K ∧
      P.snd = uniformFinMeasure K ∧ P'.snd = uniformFinMeasure K ∧
      shannonEntropyReal P.fst = Real.log K ∧ shannonEntropyReal P'.fst = Real.log K ∧
      shannonEntropyReal P.snd = Real.log K ∧ shannonEntropyReal P'.snd = Real.log K ∧
      activeCodeCount P.fst = K ∧ activeCodeCount P'.fst = K ∧
      activeCodeCount P.snd = K ∧ activeCodeCount P'.snd = K ∧
      mutualInfo P = ENNReal.ofReal (Real.log K) ∧
      mutualInfo P' = ENNReal.ofReal (Real.log K) ∧
      tableAgreement P = 1 ∧ tableAgreement P' = 0 ∧ matchedTableAgreement P' = 1 := by
  dsimp only
  rw [diagChannel_def]
  refine ⟨inferInstance, inferInstance, fst_permChannel _ _, fst_permChannel _ _,
    snd_permChannel_uniformFinMeasure _, snd_permChannel_uniformFinMeasure _,
    by rw [fst_permChannel, shannonEntropyReal_uniformFinMeasure],
    by rw [fst_permChannel, shannonEntropyReal_uniformFinMeasure],
    by rw [snd_permChannel_uniformFinMeasure, shannonEntropyReal_uniformFinMeasure],
    by rw [snd_permChannel_uniformFinMeasure, shannonEntropyReal_uniformFinMeasure],
    by rw [fst_permChannel, activeCodeCount_uniformFinMeasure],
    by rw [fst_permChannel, activeCodeCount_uniformFinMeasure],
    by rw [snd_permChannel_uniformFinMeasure, activeCodeCount_uniformFinMeasure],
    by rw [snd_permChannel_uniformFinMeasure, activeCodeCount_uniformFinMeasure],
    by rw [mutualInfo_permChannel, shannonEntropyReal_uniformFinMeasure],
    by rw [mutualInfo_permChannel, shannonEntropyReal_uniformFinMeasure],
    by rw [← diagChannel_def, tableAgreement_diagChannel],
    tableAgreement_permChannel_of_mem_derangements _ hπ, matchedTableAgreement_permChannel _ _⟩

/-- **Proposition (`prop:marginal-impossibility`)**: for every $K \ge 2$, there exist coupled
channels $P, P'$ on `Fin K × Fin K` with identical uniform marginals, entropies, active-code
counts, and mutual information $\log K$, yet $\mathcal{A}(P) = 1$, $\mathcal{A}(P') = 0$, and
matched agreement $\mathcal{A}_{\mathrm{match}}(P') = 1$. -/
theorem marginal_impossibility {K : ℕ} (hK : 2 ≤ K) :
    ∃ P P' : Measure (Fin K × Fin K),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure P' ∧
      P.fst = P'.fst ∧ P.snd = P'.snd ∧
      shannonEntropyReal P.fst = shannonEntropyReal P'.fst ∧
      shannonEntropyReal P.snd = shannonEntropyReal P'.snd ∧
      activeCodeCount P.fst = activeCodeCount P'.fst ∧
      activeCodeCount P.snd = activeCodeCount P'.snd ∧
      mutualInfo P = ENNReal.ofReal (Real.log K) ∧
      mutualInfo P' = ENNReal.ofReal (Real.log K) ∧
      tableAgreement P = 1 ∧ tableAgreement P' = 0 ∧ matchedTableAgreement P' = 1 := by
  have : NeZero K := ⟨by omega⟩
  obtain ⟨π, hπ⟩ := exists_derangement_fin hK
  rcases marginal_impossibility_of_derangement hπ with
    ⟨hP, hP', hfst, hfst', hsnd, hsnd', hHf, hHf', hHs, hHs', hAf, hAf', hAs, hAs',
      hMI, hMI', hA, hA', hM'⟩
  exact ⟨diagChannel (uniformFinMeasure K), permChannel (uniformFinMeasure K) π, hP, hP',
    hfst.trans hfst'.symm, hsnd.trans hsnd'.symm, hHf.trans hHf'.symm, hHs.trans hHs'.symm,
    hAf.trans hAf'.symm, hAs.trans hAs'.symm, hMI, hMI', hA, hA', hM'⟩

/-- Concrete `VAECodebookSystem` realizing `permChannel μ π`. -/
noncomputable def permCodebookSystem {𝓚 : Type*} [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] [Countable 𝓚] (μ : Measure 𝓚) [IsProbabilityMeasure μ]
    (π : Equiv.Perm 𝓚) : VAECodebookSystem 𝓚 𝓚 𝓚 where
  pData := μ
  qEnc := Kernel.deterministic id measurable_id
  pPost := Kernel.deterministic id measurable_id
  cEnc := id
  cDec := π
  pData_prob := inferInstance
  qEnc_markov := inferInstance
  pPost_markov := inferInstance
  measurable_cEnc := measurable_id
  measurable_cDec := measurable_of_countable π

@[simp]
theorem aggEncoder_permCodebookSystem {𝓚 : Type*} [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] [Countable 𝓚] (μ : Measure 𝓚) [IsProbabilityMeasure μ]
    (π : Equiv.Perm 𝓚) :
    aggEncoder (permCodebookSystem μ π) = μ := by
  rw [aggEncoder_def]
  change (Kernel.deterministic id measurable_id) ∘ₘ μ = μ
  rw [Measure.deterministic_comp_eq_map, Measure.map_id]

@[simp]
theorem jointCodeTable_permCodebookSystem {𝓚 : Type*} [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] [Countable 𝓚] (μ : Measure 𝓚) [IsProbabilityMeasure μ]
    (π : Equiv.Perm 𝓚) :
    jointCodeTable (permCodebookSystem μ π) = permChannel μ π := by
  rw [jointCodeTable_def, aggEncoder_permCodebookSystem, permChannel_def]; rfl

/-- Codebook agreement of `permCodebookSystem μ π` equals `tableAgreement (permChannel μ π)`. -/
theorem codebookAgreement_permCodebookSystem {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] (μ : Measure 𝓚) [IsProbabilityMeasure μ]
    (π : Equiv.Perm 𝓚) :
    codebookAgreement (permCodebookSystem μ π) = tableAgreement (permChannel μ π) := by
  rw [codebookAgreement_eq_sum_diag, jointCodeTable_permCodebookSystem, tableAgreement_def]

/-- Effective code rate of `permCodebookSystem μ π` equals the Shannon entropy of `μ`. -/
theorem effectiveCodeRate_permCodebookSystem {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] (μ : Measure 𝓚) [IsProbabilityMeasure μ]
    (π : Equiv.Perm 𝓚) :
    effectiveCodeRate (permCodebookSystem μ π) = ENNReal.ofReal (shannonEntropyReal μ) := by
  rw [effectiveCodeRate_def, jointCodeTable_permCodebookSystem, mutualInfo_permChannel]

/-- Concrete `VAECodebookSystem` realizing `diagChannel (uniformFinMeasure K)`. -/
noncomputable def diagCodebookSystem (K : ℕ) [NeZero K] :
    VAECodebookSystem (Fin K) (Fin K) (Fin K) :=
  permCodebookSystem (uniformFinMeasure K) (Equiv.refl (Fin K))

theorem diagCodebookSystem_def (K : ℕ) [NeZero K] :
    diagCodebookSystem K = permCodebookSystem (uniformFinMeasure K) (Equiv.refl (Fin K)) := by rfl

/-- The joint codebook table of `diagCodebookSystem K` is `diagChannel (uniformFinMeasure K)`. -/
theorem jointCodeTable_diagCodebookSystem (K : ℕ) [NeZero K] :
    jointCodeTable (diagCodebookSystem K) = diagChannel (uniformFinMeasure K) := by
  rw [diagCodebookSystem_def, jointCodeTable_permCodebookSystem, diagChannel_def]

/-- `diagCodebookSystem K` attains unit codebook agreement. -/
theorem codebookAgreement_diagCodebookSystem (K : ℕ) [NeZero K] :
    codebookAgreement (diagCodebookSystem K) = 1 := by
  rw [diagCodebookSystem_def, codebookAgreement_permCodebookSystem, ← diagChannel_def,
    tableAgreement_diagChannel]

/-- The effective code rate of `diagCodebookSystem K` equals `log K`. -/
theorem effectiveCodeRate_diagCodebookSystem (K : ℕ) [NeZero K] :
    effectiveCodeRate (diagCodebookSystem K) = ENNReal.ofReal (Real.log K) := by
  rw [diagCodebookSystem_def, effectiveCodeRate_permCodebookSystem,
    shannonEntropyReal_uniformFinMeasure]

/-- A uniform derangement codebook system has zero codebook agreement. -/
theorem codebookAgreement_permCodebookSystem_of_mem_derangements {K : ℕ} [NeZero K]
    {π : Equiv.Perm (Fin K)} (hπ : π ∈ derangements (Fin K)) :
    codebookAgreement (permCodebookSystem (uniformFinMeasure K) π) = 0 := by
  rw [codebookAgreement_permCodebookSystem, tableAgreement_permChannel_of_mem_derangements _ hπ]

end MarginalImpossibility

section NonuniformImpossibility

/-- For fixed marginals `μ`, the maximum raw agreement over permutation channels is `1`. -/
theorem max_tableAgreement_permChannel {𝓚 : Type*} [Fintype 𝓚]
    [MeasurableSpace 𝓚] [MeasurableSingletonClass 𝓚] (μ : Measure 𝓚) [IsProbabilityMeasure μ] :
    (⨆ π : Equiv.Perm 𝓚, tableAgreement (permChannel μ π)) = 1 := by
  refine le_antisymm (ciSup_le fun π ↦ ?_) ?_
  · exact (tableAgreement_le_matchedTableAgreement _).trans_eq
      (matchedTableAgreement_permChannel μ π)
  · exact le_ciSup_of_le
      (Set.finite_range fun τ : Equiv.Perm 𝓚 ↦ tableAgreement (permChannel μ τ)).bddAbove
      (Equiv.refl 𝓚) (by rw [← diagChannel_def]; exact (tableAgreement_diagChannel μ).ge)

/-- For `2 ≤ Fintype.card 𝓚` and any `μ`, the minimum raw agreement over permutations is `0`. -/
theorem min_tableAgreement_permChannel {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] (hK : 2 ≤ Fintype.card 𝓚) (μ : Measure 𝓚) :
    (⨅ π : Equiv.Perm 𝓚, tableAgreement (permChannel μ π)) = 0 := by
  obtain ⟨π₀, hπ₀⟩ := exists_derangement_of_two_le_card hK
  refine le_antisymm ?_ (le_ciInf fun π ↦ by
    rw [tableAgreement_def]
    exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  exact ciInf_le_of_le
    (Set.finite_range fun τ : Equiv.Perm 𝓚 ↦ tableAgreement (permChannel μ τ)).bddBelow π₀
    (tableAgreement_permChannel_of_mem_derangements μ hπ₀).le

/-- **Quantitative ambiguity bound (`app:nonuniform-impossibility`)**: for `2 ≤ Fintype.card 𝓚`
and any marginal `μ`, the worst-case range of raw agreement across permutation channels is `1`. -/
theorem ambiguity_range_permChannel {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] (hK : 2 ≤ Fintype.card 𝓚)
    (μ : Measure 𝓚) [IsProbabilityMeasure μ] :
    (⨆ π : Equiv.Perm 𝓚, tableAgreement (permChannel μ π)) -
      (⨅ π : Equiv.Perm 𝓚, tableAgreement (permChannel μ π)) = 1 := by
  rw [max_tableAgreement_permChannel, min_tableAgreement_permChannel hK, sub_zero]

/-- **Lower bound for identical-marginal couplings**: any probability coupling `P` with
`P.fst = μ` and `P.snd = μ` satisfies `2 * μ.real {i} - 1 ≤ P.real {(i, i)}`. -/
theorem two_mul_measureReal_sub_one_le_diag {𝓚 : Type*} [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] (P : Measure (𝓚 × 𝓚)) [IsProbabilityMeasure P]
    {μ : Measure 𝓚} (hfst : P.fst = μ) (hsnd : P.snd = μ) (i : 𝓚) :
    2 * μ.real {i} - 1 ≤ P.real {(i, i)} := by
  let A : Set (𝓚 × 𝓚) := Prod.fst ⁻¹' {i}
  let B : Set (𝓚 × 𝓚) := Prod.snd ⁻¹' {i}
  have hB : MeasurableSet B := measurable_snd (measurableSet_singleton i)
  have hAB : A ∩ B = {(i, i)} := by ext ⟨a, b⟩; simp [A, B]
  have hP_A : P.real A = μ.real {i} := by
    rw [← hfst, Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton i)]
  have hP_B : P.real B = μ.real {i} := by
    rw [← hsnd, Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton i)]
  have hie : P.real (A ∪ B) + P.real (A ∩ B) = P.real A + P.real B :=
    measureReal_union_add_inter hB
  have huniv : P.real (A ∪ B) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [hAB, hP_A, hP_B] at hie; linarith

/-- Any probability coupling `P` with `P.fst = μ` and `P.snd = μ` satisfies
`2 * μ.real {i} - 1 ≤ tableAgreement P` for every `i`. -/
theorem two_mul_measureReal_sub_one_le_tableAgreement {𝓚 : Type*} [Fintype 𝓚]
    [MeasurableSpace 𝓚] [MeasurableSingletonClass 𝓚] (P : Measure (𝓚 × 𝓚))
    [IsProbabilityMeasure P] {μ : Measure 𝓚} (hfst : P.fst = μ) (hsnd : P.snd = μ) (i : 𝓚) :
    2 * μ.real {i} - 1 ≤ tableAgreement P := by
  refine (two_mul_measureReal_sub_one_le_diag P hfst hsnd i).trans ?_
  rw [tableAgreement_def]
  exact Finset.single_le_sum (f := fun j ↦ P.real {(j, j)})
    (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ i)

/-- If some code `i` has mass `μ.real {i} > 1 / 2`, every identical-marginal coupling has
strictly positive agreement `0 < tableAgreement P`. -/
theorem tableAgreement_pos_of_half_lt_marginal {𝓚 : Type*} [Fintype 𝓚] [MeasurableSpace 𝓚]
    [MeasurableSingletonClass 𝓚] (P : Measure (𝓚 × 𝓚)) [IsProbabilityMeasure P]
    {μ : Measure 𝓚} (hfst : P.fst = μ) (hsnd : P.snd = μ)
    (hgt : ∃ i : 𝓚, 1 / 2 < μ.real {i}) : 0 < tableAgreement P := by
  obtain ⟨i, hi⟩ := hgt
  linarith [two_mul_measureReal_sub_one_le_tableAgreement P hfst hsnd i]

private lemma intervalOverlap_add_split (A B u v w : ℝ) (huv : u ≤ v) (hvw : v ≤ w) :
    max 0 (min B v - max A u) + max 0 (min B w - max A v) = max 0 (min B w - max A u) := by
  rcases le_total (min B w) (max A u) with h0 | hpos
  · have h1 : min B v - max A u ≤ 0 := by linarith [min_le_min_left B hvw]
    have h2 : min B w - max A v ≤ 0 := by linarith [max_le_max_left A huv]
    rw [max_eq_left h1, max_eq_left h2, add_zero, max_eq_left (sub_nonpos.mpr h0)]
  · rcases le_total v (max A u) with hvu | huv'
    · have h1 : min B v - max A u ≤ 0 := sub_nonpos.mpr ((min_le_right B v).trans hvu)
      have hmax : max A v = max A u :=
        le_antisymm (max_le (le_max_left A u) hvu) (max_le_max_left A huv)
      rw [max_eq_left h1, zero_add, hmax]
    · rcases le_total (min B w) v with hwv | hvw'
      · have h2 : min B w - max A v ≤ 0 := sub_nonpos.mpr (hwv.trans (le_max_right A v))
        have hmin : min B v = min B w :=
          le_antisymm (min_le_min_left B hvw) (le_min (min_le_left B w) hwv)
        rw [max_eq_left h2, add_zero, hmin]
      · have hA : A ≤ v := (le_max_left A u).trans huv'
        have hvB : v ≤ B := hvw'.trans (min_le_left B w)
        rw [min_eq_right hvB, max_eq_right hA, max_eq_right (sub_nonneg.mpr huv'),
          max_eq_right (sub_nonneg.mpr hvw'), max_eq_right (sub_nonneg.mpr hpos)]
        ring

private lemma intervalOverlap_sum_telescope (A B : ℝ) (s : ℕ → ℝ) (hs : Monotone s) (K : ℕ) :
    (∑ j ∈ Finset.range K, max 0 (min B (s (j + 1)) - max A (s j))) =
      max 0 (min B (s K) - max A (s 0)) := by
  induction K with
  | zero =>
    have h0 : min B (s 0) - max A (s 0) ≤ 0 :=
      sub_nonpos.mpr ((min_le_right B (s 0)).trans (le_max_right A (s 0)))
    simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    exact intervalOverlap_add_split A B (s 0) (s k) (s (k + 1)) (hs (Nat.zero_le k))
      (hs (Nat.le_succ k))

/-- Cumulative probability $S_k = \sum_{i < k} \mu(\{i\})$ for `Fin K`. -/
noncomputable def cumProb {K : ℕ} (μ : Measure (Fin K)) (k : ℕ) : ℝ :=
  ∑ i : Fin K, if i.1 < k then μ.real {i} else 0

theorem cumProb_def {K : ℕ} (μ : Measure (Fin K)) (k : ℕ) :
    cumProb μ k = ∑ i : Fin K, if i.1 < k then μ.real {i} else 0 := by rfl

private lemma cumProb_zero {K : ℕ} (μ : Measure (Fin K)) : cumProb μ 0 = 0 := by simp [cumProb_def]

private lemma cumProb_self {K : ℕ} (μ : Measure (Fin K)) [IsProbabilityMeasure μ] :
    cumProb μ K = 1 := by
  have h : cumProb μ K = ∑ i : Fin K, μ.real {i} :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  have hdisj : Pairwise fun i j : Fin K ↦ Disjoint ({i} : Set (Fin K)) {j} :=
    fun i j h ↦ by simp [h]
  rw [h, ← measureReal_iUnion_fintype hdisj (fun i ↦ measurableSet_singleton i),
    Set.iUnion_of_singleton, probReal_univ]

private lemma cumProb_succ_eq {K : ℕ} (μ : Measure (Fin K)) (j : ℕ) (hj : j < K) :
    cumProb μ (j + 1) = cumProb μ j + μ.real {⟨j, hj⟩} := by
  have hsub : cumProb μ (j + 1) - cumProb μ j = μ.real {⟨j, hj⟩} := by
    rw [cumProb_def, cumProb_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin K, ((if i.1 < j + 1 then μ.real {i} else 0) -
        (if i.1 < j then μ.real {i} else 0)) = if i = ⟨j, hj⟩ then μ.real {⟨j, hj⟩} else 0 := by
      intro i; by_cases hi : i = ⟨j, hj⟩
      · subst hi; simp
      · have hne : i.1 ≠ j := fun h ↦ hi (Fin.ext h)
        have hlt : i.1 < j + 1 ↔ i.1 < j := by omega
        split_ifs <;> simp_all
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp
  linarith

private lemma cumProb_monotone {K : ℕ} (μ : Measure (Fin K)) : Monotone (cumProb μ) := by
  intro a b hab
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs <;> first | exact le_rfl | omega | exact measureReal_nonneg

private lemma cumProb_nonneg {K : ℕ} (μ : Measure (Fin K)) (k : ℕ) : 0 ≤ cumProb μ k :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]

private lemma cumProb_le_one {K : ℕ} (μ : Measure (Fin K)) [IsProbabilityMeasure μ] (k : ℕ) :
    cumProb μ k ≤ 1 := by
  by_cases hk : k ≤ K
  · exact (cumProb_monotone μ hk).trans_eq (cumProb_self μ)
  · have hk' : K ≤ k := Nat.le_of_not_ge hk
    have h : cumProb μ k = cumProb μ K := Finset.sum_congr rfl fun i _ ↦ by
      simp [lt_of_lt_of_le i.isLt hk', i.isLt]
    rw [h, cumProb_self]

/-- Overlap weight between interval $[S_i, S_{i+1})$ and the $(1/2) \bmod 1$ shift of
$[S_j, S_{j+1})$ on $[0, 1)$. -/
noncomputable def halfShiftWeight {K : ℕ} (μ : Measure (Fin K)) (i j : Fin K) : ℝ :=
  let a₁ := cumProb μ i.1; let b₁ := cumProb μ (i.1 + 1)
  let a₂ := cumProb μ j.1; let b₂ := cumProb μ (j.1 + 1)
  max 0 (min b₁ (b₂ - 1 / 2) - max a₁ (a₂ - 1 / 2)) +
    max 0 (min b₁ (b₂ + 1 / 2) - max a₁ (a₂ + 1 / 2))

theorem halfShiftWeight_def {K : ℕ} (μ : Measure (Fin K)) (i j : Fin K) :
    halfShiftWeight μ i j =
      max 0 (min (cumProb μ (i.1 + 1)) (cumProb μ (j.1 + 1) - 1 / 2) -
        max (cumProb μ i.1) (cumProb μ j.1 - 1 / 2)) +
      max 0 (min (cumProb μ (i.1 + 1)) (cumProb μ (j.1 + 1) + 1 / 2) -
        max (cumProb μ i.1) (cumProb μ j.1 + 1 / 2)) := by rfl

private lemma halfShiftWeight_nonneg {K : ℕ} (μ : Measure (Fin K)) (i j : Fin K) :
    0 ≤ halfShiftWeight μ i j :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

private lemma halfShiftWeight_sum_snd {K : ℕ} (μ : Measure (Fin K)) [IsProbabilityMeasure μ]
    (i : Fin K) : (∑ j : Fin K, halfShiftWeight μ i j) = μ.real {i} := by
  let a₁ := cumProb μ i.1; let b₁ := cumProb μ (i.1 + 1)
  have ha1_nn : 0 ≤ a₁ := cumProb_nonneg μ i.1
  have hb1_le1 : b₁ ≤ 1 := cumProb_le_one μ (i.1 + 1)
  have hb1_eq : b₁ = a₁ + μ.real {i} := by simpa [a₁, b₁] using cumProb_succ_eq μ i.1 i.isLt
  have hsum1 : (∑ j : Fin K, max 0 (min b₁ (cumProb μ (j.1 + 1) - 1 / 2) -
      max a₁ (cumProb μ j.1 - 1 / 2))) = max 0 (min b₁ (1 / 2) - max a₁ 0) := by
    rw [Fin.sum_univ_eq_sum_range (n := K) fun j : ℕ ↦
        max 0 (min b₁ (cumProb μ (j + 1) - 1 / 2) - max a₁ (cumProb μ j - 1 / 2)),
      intervalOverlap_sum_telescope a₁ b₁ (fun j ↦ cumProb μ j - 1 / 2)
        (fun a b hab ↦ by linarith [cumProb_monotone μ hab]) K,
      cumProb_zero, cumProb_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      max_eq_left (by linarith : (0 : ℝ) - 1 / 2 ≤ a₁), max_eq_left ha1_nn]
  have hsum2 : (∑ j : Fin K, max 0 (min b₁ (cumProb μ (j.1 + 1) + 1 / 2) -
      max a₁ (cumProb μ j.1 + 1 / 2))) = max 0 (min b₁ 1 - max a₁ (1 / 2)) := by
    rw [Fin.sum_univ_eq_sum_range (n := K) fun j : ℕ ↦
        max 0 (min b₁ (cumProb μ (j + 1) + 1 / 2) - max a₁ (cumProb μ j + 1 / 2)),
      intervalOverlap_sum_telescope a₁ b₁ (fun j ↦ cumProb μ j + 1 / 2)
        (fun a b hab ↦ by linarith [cumProb_monotone μ hab]) K,
      cumProb_zero, cumProb_self, zero_add,
      min_eq_left (hb1_le1.trans (by norm_num)), min_eq_left hb1_le1]
  calc (∑ j : Fin K, halfShiftWeight μ i j)
      = (∑ j : Fin K, max 0 (min b₁ (cumProb μ (j.1 + 1) - 1 / 2) -
          max a₁ (cumProb μ j.1 - 1 / 2))) +
        (∑ j : Fin K, max 0 (min b₁ (cumProb μ (j.1 + 1) + 1 / 2) -
          max a₁ (cumProb μ j.1 + 1 / 2))) := Finset.sum_add_distrib
    _ = max 0 (min b₁ (1 / 2) - max a₁ 0) + max 0 (min b₁ 1 - max a₁ (1 / 2)) := by
        rw [hsum1, hsum2]
    _ = max 0 (min b₁ 1 - max a₁ 0) :=
        intervalOverlap_add_split a₁ b₁ 0 (1 / 2) 1 (by norm_num) (by norm_num)
    _ = μ.real {i} := by
        rw [min_eq_left hb1_le1, max_eq_left ha1_nn, hb1_eq, add_sub_cancel_left,
          max_eq_right measureReal_nonneg]

private lemma halfShiftWeight_sum_fst {K : ℕ} (μ : Measure (Fin K)) [IsProbabilityMeasure μ]
    (j : Fin K) : (∑ i : Fin K, halfShiftWeight μ i j) = μ.real {j} := by
  let a₂ := cumProb μ j.1; let b₂ := cumProb μ (j.1 + 1)
  have ha2_nn : 0 ≤ a₂ := cumProb_nonneg μ j.1
  have hb2_le1 : b₂ ≤ 1 := cumProb_le_one μ (j.1 + 1)
  have hb2_eq : b₂ = a₂ + μ.real {j} := by simpa [a₂, b₂] using cumProb_succ_eq μ j.1 j.isLt
  have hsum1 : (∑ i : Fin K, max 0 (min (cumProb μ (i.1 + 1)) (b₂ - 1 / 2) -
      max (cumProb μ i.1) (a₂ - 1 / 2))) = max 0 (min b₂ 1 - max a₂ (1 / 2)) := by
    simp_rw [min_comm (cumProb μ _) (b₂ - 1 / 2), max_comm (cumProb μ _) (a₂ - 1 / 2)]
    rw [Fin.sum_univ_eq_sum_range (n := K) fun i : ℕ ↦
        max 0 (min (b₂ - 1 / 2) (cumProb μ (i + 1)) - max (a₂ - 1 / 2) (cumProb μ i)),
      intervalOverlap_sum_telescope (a₂ - 1 / 2) (b₂ - 1 / 2) (cumProb μ) (cumProb_monotone μ) K,
      cumProb_zero, cumProb_self, min_eq_left (by linarith), min_eq_left hb2_le1]
    congr 1
    rcases le_total a₂ (1 / 2) with h | h
    · rw [max_eq_right (by linarith), max_eq_right h]; ring
    · rw [max_eq_left (by linarith), max_eq_left h]; ring
  have hsum2 : (∑ i : Fin K, max 0 (min (cumProb μ (i.1 + 1)) (b₂ + 1 / 2) -
      max (cumProb μ i.1) (a₂ + 1 / 2))) = max 0 (min b₂ (1 / 2) - max a₂ 0) := by
    simp_rw [min_comm (cumProb μ _) (b₂ + 1 / 2), max_comm (cumProb μ _) (a₂ + 1 / 2)]
    rw [Fin.sum_univ_eq_sum_range (n := K) fun i : ℕ ↦
        max 0 (min (b₂ + 1 / 2) (cumProb μ (i + 1)) - max (a₂ + 1 / 2) (cumProb μ i)),
      intervalOverlap_sum_telescope (a₂ + 1 / 2) (b₂ + 1 / 2) (cumProb μ) (cumProb_monotone μ) K,
      cumProb_zero, cumProb_self, max_eq_left (by linarith : (0 : ℝ) ≤ a₂ + 1 / 2),
      max_eq_left ha2_nn]
    congr 1
    rcases le_total b₂ (1 / 2) with h | h
    · rw [min_eq_left (by linarith), min_eq_left h]; ring
    · rw [min_eq_right (by linarith), min_eq_right h]; ring
  calc (∑ i : Fin K, halfShiftWeight μ i j)
      = (∑ i : Fin K, max 0 (min (cumProb μ (i.1 + 1)) (b₂ - 1 / 2) -
          max (cumProb μ i.1) (a₂ - 1 / 2))) +
        (∑ i : Fin K, max 0 (min (cumProb μ (i.1 + 1)) (b₂ + 1 / 2) -
          max (cumProb μ i.1) (a₂ + 1 / 2))) := Finset.sum_add_distrib
    _ = max 0 (min b₂ (1 / 2) - max a₂ 0) + max 0 (min b₂ 1 - max a₂ (1 / 2)) := by
        rw [hsum1, hsum2, add_comm]
    _ = max 0 (min b₂ 1 - max a₂ 0) :=
        intervalOverlap_add_split a₂ b₂ 0 (1 / 2) 1 (by norm_num) (by norm_num)
    _ = μ.real {j} := by
        rw [min_eq_left hb2_le1, max_eq_left ha2_nn, hb2_eq, add_sub_cancel_left,
          max_eq_right measureReal_nonneg]

private lemma halfShiftWeight_diag_eq_zero {K : ℕ} (μ : Measure (Fin K)) (i : Fin K)
    (hi : μ.real {i} ≤ 1 / 2) : halfShiftWeight μ i i = 0 := by
  have hb : cumProb μ (i.1 + 1) = cumProb μ i.1 + μ.real {i} := cumProb_succ_eq μ i.1 i.isLt
  have h1 : min (cumProb μ (i.1 + 1)) (cumProb μ (i.1 + 1) - 1 / 2) -
      max (cumProb μ i.1) (cumProb μ i.1 - 1 / 2) ≤ 0 := by
    linarith [min_le_right (cumProb μ (i.1 + 1)) (cumProb μ (i.1 + 1) - 1 / 2),
      le_max_left (cumProb μ i.1) (cumProb μ i.1 - 1 / 2)]
  have h2 : min (cumProb μ (i.1 + 1)) (cumProb μ (i.1 + 1) + 1 / 2) -
      max (cumProb μ i.1) (cumProb μ i.1 + 1 / 2) ≤ 0 := by
    linarith [min_le_left (cumProb μ (i.1 + 1)) (cumProb μ (i.1 + 1) + 1 / 2),
      le_max_right (cumProb μ i.1) (cumProb μ i.1 + 1 / 2)]
  rw [halfShiftWeight_def, max_eq_left h1, max_eq_left h2, add_zero]

/-- The half-shift coupling weights sum to `1` over `Fin K × Fin K`. -/
lemma halfShiftWeight_total_sum_eq_one {K : ℕ} (μ : Measure (Fin K)) [IsProbabilityMeasure μ] :
    (∑ p : Fin K × Fin K, ENNReal.ofReal (halfShiftWeight μ p.1 p.2)) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ halfShiftWeight_nonneg μ _ j),
    halfShiftWeight_sum_snd]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ measureReal_nonneg)]
  have hdisj : Pairwise fun i j : Fin K ↦ Disjoint ({i} : Set (Fin K)) {j} :=
    fun i j h ↦ by simp [h]
  rw [← measureReal_iUnion_fintype hdisj (fun i ↦ measurableSet_singleton i),
    Set.iUnion_of_singleton, probReal_univ, ENNReal.ofReal_one]

/-- Explicit zero-agreement identical-marginal coupling on `Fin K × Fin K` induced by shifting
the cumulative interval partition of `μ` by `1 / 2` modulo `1` (`app:nonuniform-impossibility`).
-/
noncomputable def zeroAgreementCoupling {K : ℕ} (μ : Measure (Fin K))
    [IsProbabilityMeasure μ] : Measure (Fin K × Fin K) :=
  (PMF.ofFintype (fun p : Fin K × Fin K ↦ ENNReal.ofReal (halfShiftWeight μ p.1 p.2))
    (halfShiftWeight_total_sum_eq_one μ)).toMeasure

theorem zeroAgreementCoupling_def {K : ℕ} (μ : Measure (Fin K)) [IsProbabilityMeasure μ] :
    zeroAgreementCoupling μ = (PMF.ofFintype
      (fun p : Fin K × Fin K ↦ ENNReal.ofReal (halfShiftWeight μ p.1 p.2))
      (halfShiftWeight_total_sum_eq_one μ)).toMeasure := by rfl

/-- `zeroAgreementCoupling μ` is a probability measure on `Fin K × Fin K`. -/
instance instIsProbabilityMeasureZeroAgreementCoupling {K : ℕ} (μ : Measure (Fin K))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (zeroAgreementCoupling μ) := by
  rw [zeroAgreementCoupling_def]; infer_instance

/-- Real singleton mass of `zeroAgreementCoupling μ` at `(i, j)` equals `halfShiftWeight μ i j`.
-/
theorem zeroAgreementCoupling_real_singleton {K : ℕ} (μ : Measure (Fin K))
    [IsProbabilityMeasure μ] (i j : Fin K) :
    (zeroAgreementCoupling μ).real {(i, j)} = halfShiftWeight μ i j := by
  rw [zeroAgreementCoupling_def, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (i, j)),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (halfShiftWeight_nonneg μ i j)]

/-- The first marginal of `zeroAgreementCoupling μ` equals `μ`. -/
theorem fst_zeroAgreementCoupling {K : ℕ} (μ : Measure (Fin K)) [IsProbabilityMeasure μ] :
    (zeroAgreementCoupling μ).fst = μ := by
  refine Measure.ext_of_measureReal_singleton fun i ↦ ?_
  have hpre : Prod.fst ⁻¹' ({i} : Set (Fin K)) = ⋃ j : Fin K, {(i, j)} := by
    ext ⟨a, b⟩; simp [eq_comm]
  have hdisj : Pairwise fun a b : Fin K ↦ Disjoint ({(i, a)} : Set (Fin K × Fin K)) {(i, b)} :=
    fun a b h ↦ by simp [h]
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton i), hpre, ← Measure.real,
    measureReal_iUnion_fintype hdisj (fun j ↦ measurableSet_singleton (i, j))]
  simp_rw [zeroAgreementCoupling_real_singleton, halfShiftWeight_sum_snd]

/-- The second marginal of `zeroAgreementCoupling μ` equals `μ`. -/
theorem snd_zeroAgreementCoupling {K : ℕ} (μ : Measure (Fin K)) [IsProbabilityMeasure μ] :
    (zeroAgreementCoupling μ).snd = μ := by
  refine Measure.ext_of_measureReal_singleton fun j ↦ ?_
  have hpre : Prod.snd ⁻¹' ({j} : Set (Fin K)) = ⋃ i : Fin K, {(i, j)} := by
    ext ⟨a, b⟩; simp [eq_comm]
  have hdisj : Pairwise fun a b : Fin K ↦ Disjoint ({(a, j)} : Set (Fin K × Fin K)) {(b, j)} :=
    fun a b h ↦ by simp [h]
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton j), hpre, ← Measure.real,
    measureReal_iUnion_fintype hdisj (fun i ↦ measurableSet_singleton (i, j))]
  simp_rw [zeroAgreementCoupling_real_singleton, halfShiftWeight_sum_fst]

/-- When every atom of `μ` has mass at most `1 / 2`, `zeroAgreementCoupling μ` has zero table
agreement. -/
theorem tableAgreement_zeroAgreementCoupling_eq_zero {K : ℕ} (μ : Measure (Fin K))
    [IsProbabilityMeasure μ] (hle : ∀ i : Fin K, μ.real {i} ≤ 1 / 2) :
    tableAgreement (zeroAgreementCoupling μ) = 0 := by
  rw [tableAgreement_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [zeroAgreementCoupling_real_singleton]
  exact halfShiftWeight_diag_eq_zero μ i (hle i)

/-- **Exact identical-marginal coupling characterization (`app:nonuniform-impossibility`)**:
a probability measure `μ` on `Fin K` admits a zero-agreement coupling `P` with `P.fst = μ` and
`P.snd = μ` if and only if every atom satisfies `μ.real {i} ≤ 1 / 2`. -/
theorem exists_coupling_marginals_eq_and_tableAgreement_eq_zero_iff {K : ℕ}
    (μ : Measure (Fin K)) [IsProbabilityMeasure μ] :
    (∃ P : Measure (Fin K × Fin K), IsProbabilityMeasure P ∧ P.fst = μ ∧ P.snd = μ ∧
      tableAgreement P = 0) ↔ ∀ i : Fin K, μ.real {i} ≤ 1 / 2 := by
  constructor
  · rintro ⟨P, _, hfst, hsnd, hzero⟩ i; by_contra! hgt
    linarith [tableAgreement_pos_of_half_lt_marginal P hfst hsnd ⟨i, hgt⟩]
  · intro hle
    exact ⟨zeroAgreementCoupling μ, inferInstance, fst_zeroAgreementCoupling μ,
      snd_zeroAgreementCoupling μ, tableAgreement_zeroAgreementCoupling_eq_zero μ hle⟩

end NonuniformImpossibility

section ClosedFormSeparations

/-- Trivial collapse table (`app:closed-form-separations`): Dirac mass at `(0, 0)`. -/
noncomputable def trivialCollapseTable (K : ℕ) [NeZero K] : Measure (Fin K × Fin K) :=
  Measure.dirac ((0 : Fin K), (0 : Fin K))

theorem trivialCollapseTable_def (K : ℕ) [NeZero K] :
    trivialCollapseTable K = Measure.dirac ((0 : Fin K), (0 : Fin K)) := by rfl

/-- `trivialCollapseTable K` is a probability measure. -/
instance instIsProbabilityMeasureTrivialCollapseTable (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (trivialCollapseTable K) := by
  rw [trivialCollapseTable_def]; infer_instance

@[simp]
theorem fst_trivialCollapseTable (K : ℕ) [NeZero K] :
    (trivialCollapseTable K).fst = Measure.dirac (0 : Fin K) := by
  rw [trivialCollapseTable_def, Measure.fst, Measure.map_dirac' measurable_fst]

@[simp]
theorem snd_trivialCollapseTable (K : ℕ) [NeZero K] :
    (trivialCollapseTable K).snd = Measure.dirac (0 : Fin K) := by
  rw [trivialCollapseTable_def, Measure.snd, Measure.map_dirac' measurable_snd]

/-- The first marginal of `trivialCollapseTable K` has `1` active code. -/
theorem activeCodeCount_fst_trivialCollapseTable (K : ℕ) [NeZero K] :
    activeCodeCount (trivialCollapseTable K).fst = 1 := by
  rw [fst_trivialCollapseTable, activeCodeCount_dirac]

/-- The second marginal of `trivialCollapseTable K` has `1` active code. -/
theorem activeCodeCount_snd_trivialCollapseTable (K : ℕ) [NeZero K] :
    activeCodeCount (trivialCollapseTable K).snd = 1 := by
  rw [snd_trivialCollapseTable, activeCodeCount_dirac]

/-- The first marginal of `trivialCollapseTable K` has zero Shannon entropy. -/
theorem shannonEntropyReal_fst_trivialCollapseTable (K : ℕ) [NeZero K] :
    shannonEntropyReal (trivialCollapseTable K).fst = 0 := by
  rw [fst_trivialCollapseTable, shannonEntropyReal_dirac]

/-- The second marginal of `trivialCollapseTable K` has zero Shannon entropy. -/
theorem shannonEntropyReal_snd_trivialCollapseTable (K : ℕ) [NeZero K] :
    shannonEntropyReal (trivialCollapseTable K).snd = 0 := by
  rw [snd_trivialCollapseTable, shannonEntropyReal_dirac]

/-- The mutual information of `trivialCollapseTable K` vanishes. -/
theorem mutualInfo_trivialCollapseTable (K : ℕ) [NeZero K] :
    mutualInfo (trivialCollapseTable K) = 0 := by
  rw [mutualInfo_def, fst_trivialCollapseTable, snd_trivialCollapseTable,
    Measure.dirac_prod_dirac, trivialCollapseTable_def, klDiv_self]

/-- The table agreement of `trivialCollapseTable K` equals `1`. -/
theorem tableAgreement_trivialCollapseTable (K : ℕ) [NeZero K] :
    tableAgreement (trivialCollapseTable K) = 1 := by
  rw [tableAgreement_def, trivialCollapseTable_def]
  have hterm : ∀ i : Fin K, (Measure.dirac ((0 : Fin K), (0 : Fin K))).real {(i, i)} =
      if i = 0 then 1 else 0 := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp [Measure.real, Measure.dirac_apply']
    · have hne : ((0 : Fin K), (0 : Fin K)) ∉ ({(i, i)} : Set (Fin K × Fin K)) := by
        simp [Ne.symm hi]
      rw [ite_eq_right_iff.mpr (fun he ↦ (hi he).elim), Measure.real,
        Measure.dirac_apply' _ (measurableSet_singleton (i, i)), Set.indicator_of_notMem hne]; simp
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp

/-- Many-to-one reading table (`app:closed-form-separations`): uniform encoder codes `i : Fin K`
mapped to `0 : Fin K`. -/
noncomputable def manyToOneTable (K : ℕ) [NeZero K] : Measure (Fin K × Fin K) :=
  (uniformFinMeasure K).map fun i ↦ (i, (0 : Fin K))

theorem manyToOneTable_def (K : ℕ) [NeZero K] :
    manyToOneTable K = (uniformFinMeasure K).map fun i ↦ (i, (0 : Fin K)) := by rfl

/-- `manyToOneTable K` is a probability measure. -/
instance instIsProbabilityMeasureManyToOneTable (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (manyToOneTable K) := by
  rw [manyToOneTable_def]
  have : AEMeasurable (fun i : Fin K ↦ (i, (0 : Fin K))) (uniformFinMeasure K) :=
    (measurable_of_finite _).aemeasurable
  infer_instance

@[simp]
theorem manyToOneTable_singleton (K : ℕ) [NeZero K] (i j : Fin K) :
    manyToOneTable K {(i, j)} = if j = 0 then (K : ℝ≥0∞)⁻¹ else 0 := by
  rw [manyToOneTable_def, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  by_cases hj : j = 0
  · subst hj
    have hpre : (fun k : Fin K ↦ (k, (0 : Fin K))) ⁻¹' {(i, 0)} = {i} := by ext k; simp
    simp [hpre]
  · have hpre : (fun k : Fin K ↦ (k, (0 : Fin K))) ⁻¹' {(i, j)} = ∅ := by
      ext k; simp [Ne.symm hj]
    rw [ite_eq_right_iff.mpr (fun he ↦ (hj he).elim), hpre, measure_empty]

@[simp]
theorem fst_manyToOneTable (K : ℕ) [NeZero K] :
    (manyToOneTable K).fst = uniformFinMeasure K := by
  rw [manyToOneTable_def, Measure.fst, Measure.map_map measurable_fst (measurable_of_finite _)]
  exact Measure.map_id

@[simp]
theorem snd_manyToOneTable (K : ℕ) [NeZero K] :
    (manyToOneTable K).snd = Measure.dirac (0 : Fin K) := by
  rw [manyToOneTable_def, Measure.snd, Measure.map_map measurable_snd (measurable_of_finite _)]
  change (uniformFinMeasure K).map (fun _ ↦ (0 : Fin K)) = Measure.dirac 0
  rw [Measure.map_const, measure_univ, one_smul]

/-- The first marginal of `manyToOneTable K` has `K` active codes. -/
theorem activeCodeCount_fst_manyToOneTable (K : ℕ) [NeZero K] :
    activeCodeCount (manyToOneTable K).fst = K := by
  rw [fst_manyToOneTable, activeCodeCount_uniformFinMeasure]

/-- The second marginal of `manyToOneTable K` has `1` active code. -/
theorem activeCodeCount_snd_manyToOneTable (K : ℕ) [NeZero K] :
    activeCodeCount (manyToOneTable K).snd = 1 := by
  rw [snd_manyToOneTable, activeCodeCount_dirac]

/-- The first marginal of `manyToOneTable K` has Shannon entropy `Real.log K`. -/
theorem shannonEntropyReal_fst_manyToOneTable (K : ℕ) [NeZero K] :
    shannonEntropyReal (manyToOneTable K).fst = Real.log K := by
  rw [fst_manyToOneTable, shannonEntropyReal_uniformFinMeasure]

/-- The second marginal of `manyToOneTable K` has zero Shannon entropy. -/
theorem shannonEntropyReal_snd_manyToOneTable (K : ℕ) [NeZero K] :
    shannonEntropyReal (manyToOneTable K).snd = 0 := by
  rw [snd_manyToOneTable, shannonEntropyReal_dirac]

/-- `manyToOneTable K` factors as the product of `uniformFinMeasure K` and `Measure.dirac 0`. -/
theorem manyToOneTable_eq_prod (K : ℕ) [NeZero K] :
    manyToOneTable K = (uniformFinMeasure K).prod (Measure.dirac (0 : Fin K)) := by
  refine Measure.ext_of_singleton fun ⟨i, j⟩ ↦ ?_
  rw [manyToOneTable_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformFinMeasure_singleton]
  by_cases hj : j = 0
  · subst hj; simp [Measure.dirac_apply']
  · have hne : (0 : Fin K) ∉ ({j} : Set (Fin K)) := by simp [Ne.symm hj]
    rw [ite_eq_right_iff.mpr (fun he ↦ (hj he).elim),
      Measure.dirac_apply' _ (measurableSet_singleton j), Set.indicator_of_notMem hne]; simp

/-- The mutual information of `manyToOneTable K` vanishes. -/
theorem mutualInfo_manyToOneTable (K : ℕ) [NeZero K] :
    mutualInfo (manyToOneTable K) = 0 := by
  rw [manyToOneTable_eq_prod, mutualInfo_prod]

/-- The table agreement of `manyToOneTable K` equals `K⁻¹`. -/
theorem tableAgreement_manyToOneTable (K : ℕ) [NeZero K] :
    tableAgreement (manyToOneTable K) = (K : ℝ)⁻¹ := by
  rw [tableAgreement_def]
  have hterm : ∀ i : Fin K, (manyToOneTable K).real {(i, i)} =
      if i = 0 then (K : ℝ)⁻¹ else 0 := fun i ↦ by
    rw [Measure.real, manyToOneTable_singleton]
    split_ifs <;> simp [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp

/-- Trivial collapse `VAECodebookSystem` realizing `trivialCollapseTable K` with
$\mathcal{A} = 1$ and $R_{\mathrm{eff}} = 0$ (`rem:agreement-collapse`). -/
noncomputable def trivialCollapseVAE (K : ℕ) [NeZero K] :
    VAECodebookSystem (Fin K) (Fin K) (Fin K) where
  pData := uniformFinMeasure K
  qEnc := Kernel.deterministic id measurable_id
  pPost := Kernel.deterministic id measurable_id
  cEnc _ := 0
  cDec _ := 0
  pData_prob := inferInstance
  qEnc_markov := inferInstance
  pPost_markov := inferInstance
  measurable_cEnc := measurable_const
  measurable_cDec := measurable_const

/-- The joint codebook table of `trivialCollapseVAE K` is `trivialCollapseTable K`. -/
theorem jointCodeTable_trivialCollapseVAE (K : ℕ) [NeZero K] :
    jointCodeTable (trivialCollapseVAE K) = trivialCollapseTable K := by
  rw [jointCodeTable_def, aggEncoder_def]
  change ((Kernel.deterministic id measurable_id) ∘ₘ uniformFinMeasure K).map
    (fun _ : Fin K ↦ ((0 : Fin K), (0 : Fin K))) = Measure.dirac ((0 : Fin K), (0 : Fin K))
  rw [Measure.deterministic_comp_eq_map, Measure.map_id, Measure.map_const, measure_univ, one_smul]

/-- `trivialCollapseVAE K` has unit codebook agreement. -/
theorem codebookAgreement_trivialCollapseVAE (K : ℕ) [NeZero K] :
    codebookAgreement (trivialCollapseVAE K) = 1 := by
  rw [codebookAgreement_eq_sum_diag, jointCodeTable_trivialCollapseVAE, ← tableAgreement_def,
    tableAgreement_trivialCollapseTable]

/-- `trivialCollapseVAE K` has zero effective code rate. -/
theorem effectiveCodeRate_trivialCollapseVAE (K : ℕ) [NeZero K] :
    effectiveCodeRate (trivialCollapseVAE K) = 0 := by
  rw [effectiveCodeRate_def, jointCodeTable_trivialCollapseVAE, mutualInfo_trivialCollapseTable]

/-- Many-to-one `VAECodebookSystem` realizing `manyToOneTable K` with $K$ active encoder codes,
$1$ active decoder code, $R_{\mathrm{eff}} = 0$, and $\mathcal{A} = K^{-1}$. -/
noncomputable def manyToOneVAE (K : ℕ) [NeZero K] :
    VAECodebookSystem (Fin K) (Fin K) (Fin K) where
  pData := uniformFinMeasure K
  qEnc := Kernel.deterministic id measurable_id
  pPost := Kernel.deterministic id measurable_id
  cEnc := id
  cDec _ := 0
  pData_prob := inferInstance
  qEnc_markov := inferInstance
  pPost_markov := inferInstance
  measurable_cEnc := measurable_id
  measurable_cDec := measurable_const

/-- The joint codebook table of `manyToOneVAE K` is `manyToOneTable K`. -/
theorem jointCodeTable_manyToOneVAE (K : ℕ) [NeZero K] :
    jointCodeTable (manyToOneVAE K) = manyToOneTable K := by
  rw [jointCodeTable_def, aggEncoder_def]
  change ((Kernel.deterministic id measurable_id) ∘ₘ uniformFinMeasure K).map
    (fun i : Fin K ↦ (i, (0 : Fin K))) = manyToOneTable K
  rw [Measure.deterministic_comp_eq_map, Measure.map_id, manyToOneTable_def]

/-- `manyToOneVAE K` has codebook agreement `K⁻¹`. -/
theorem codebookAgreement_manyToOneVAE (K : ℕ) [NeZero K] :
    codebookAgreement (manyToOneVAE K) = (K : ℝ)⁻¹ := by
  rw [codebookAgreement_eq_sum_diag, jointCodeTable_manyToOneVAE, ← tableAgreement_def,
    tableAgreement_manyToOneTable]

/-- `manyToOneVAE K` has zero effective code rate. -/
theorem effectiveCodeRate_manyToOneVAE (K : ℕ) [NeZero K] :
    effectiveCodeRate (manyToOneVAE K) = 0 := by
  rw [effectiveCodeRate_def, jointCodeTable_manyToOneVAE, mutualInfo_manyToOneTable]

/-- **Remark (`rem:agreement-collapse`)**: for every $K \ge 2$, agreement $\mathcal{A}$ and
effective code rate $R_{\mathrm{eff}}$ are independent diagnostics: there exist systems attaining
$(\mathcal{A}=1, R_{\mathrm{eff}}=0)$ and $(\mathcal{A}=0, R_{\mathrm{eff}}=\log K)$. -/
theorem agreement_and_effectiveCodeRate_independence (K : ℕ) (hK : 2 ≤ K) :
    ∃ sys₁ sys₂ : VAECodebookSystem (Fin K) (Fin K) (Fin K),
      codebookAgreement sys₁ = 1 ∧ effectiveCodeRate sys₁ = 0 ∧
      codebookAgreement sys₂ = 0 ∧ effectiveCodeRate sys₂ = ENNReal.ofReal (Real.log K) := by
  have : NeZero K := ⟨by omega⟩
  obtain ⟨π, hπ⟩ := exists_derangement_fin hK
  refine ⟨trivialCollapseVAE K, permCodebookSystem (uniformFinMeasure K) π,
    codebookAgreement_trivialCollapseVAE K, effectiveCodeRate_trivialCollapseVAE K, ?_, ?_⟩
  · rw [codebookAgreement_permCodebookSystem, tableAgreement_permChannel_of_mem_derangements _ hπ]
  · rw [effectiveCodeRate_permCodebookSystem, shannonEntropyReal_uniformFinMeasure]

end ClosedFormSeparations

end Papers.arxiv_2605_18846
